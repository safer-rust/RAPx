//! Pass numeric results from compiler processes to the interactive launcher.
use std::{
    collections::BTreeMap,
    env,
    fs::{self, File},
    io::{self, BufReader},
    path::{Path, PathBuf},
    sync::{LazyLock, Mutex},
};

pub const DIRECTORY_ENV: &str = "RAPX_REPORT_STATS_DIR";
type Counts = BTreeMap<String, usize>;

static COUNTS: LazyLock<Option<Mutex<Counts>>> =
    LazyLock::new(|| env::var_os(DIRECTORY_ENV).map(|_| Mutex::new(Counts::new())));

pub(crate) fn record(entries: &[(&str, usize)]) {
    if let Some(counts) = COUNTS.as_ref() {
        let mut counts = counts.lock().unwrap();
        for &(name, amount) in entries {
            *counts.entry(name.into()).or_default() += amount;
        }
    }
}

pub(crate) fn publish() {
    let Some(directory) = env::var_os(DIRECTORY_ENV) else {
        return;
    };
    let path = PathBuf::from(directory).join(format!("stats-{}.json", std::process::id()));
    let pending = path.with_extension("tmp");
    let result = File::create(&pending)
        .and_then(|file| {
            let counts = COUNTS.as_ref().unwrap().lock().unwrap();
            serde_json::to_writer(file, &*counts).map_err(io::Error::other)
        })
        .and_then(|()| fs::rename(pending, path));
    if let Err(error) = result {
        rap_warn!("Could not save RAPx statistics: {error}");
    }
}

#[derive(Default)]
pub struct Summary {
    pub analyses: usize,
    pub counts: BTreeMap<String, usize>,
}

impl Summary {
    pub fn collect(directory: &Path) -> io::Result<Self> {
        let mut summary = Self::default();
        for entry in fs::read_dir(directory)? {
            let path = entry?.path();
            if !path
                .file_name()
                .and_then(|name| name.to_str())
                .is_some_and(|name| name.starts_with("stats-") && name.ends_with(".json"))
            {
                continue;
            }
            let counts: Counts = serde_json::from_reader(BufReader::new(File::open(&path)?))?;
            summary.analyses += 1;
            for (name, value) in counts {
                *summary.counts.entry(name).or_default() += value;
            }
            fs::remove_file(path)?;
        }
        Ok(summary)
    }
}
