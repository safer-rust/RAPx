use std::{
    collections::HashSet,
    fs::File,
    io::{self, BufRead, BufReader, Read},
    path::Path,
};

const BYTES_PER_REFRESH: u64 = 64 * 1024;

pub(super) struct BuildProgress {
    reader: BufReader<File>,
    pending: Vec<u8>,
    packages: HashSet<String>,
    latest: String,
}

impl BuildProgress {
    pub(super) fn open(log: &Path) -> io::Result<Self> {
        Ok(Self {
            reader: BufReader::new(File::open(log)?),
            pending: Vec::new(),
            packages: HashSet::new(),
            latest: "Waiting for Cargo…".into(),
        })
    }

    pub(super) fn update(&mut self) -> &str {
        let mut reader = (&mut self.reader).take(BYTES_PER_REFRESH);
        while reader
            .read_until(b'\n', &mut self.pending)
            .is_ok_and(|n| n > 0)
            && self.pending.ends_with(b"\n")
        {
            let line = String::from_utf8_lossy(&self.pending);
            let mut words = line.split_whitespace();
            if matches!(words.next(), Some("Compiling" | "Checking"))
                && let (Some(name), Some(version)) = (words.next(), words.next())
                && version.starts_with('v')
            {
                self.packages.insert(format!("{name} {version}"));
                self.latest = line.trim().to_owned();
            }
            self.pending.clear();
        }
        &self.latest
    }

    pub(super) fn package_count(&self) -> usize {
        self.packages.len()
    }
}
