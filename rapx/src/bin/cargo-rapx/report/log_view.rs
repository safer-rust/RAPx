use crate::screen::input::{Key, KeyInput};
use rapx::util::dashboard::{Frame, Line, Tone, banner, strip_ansi, terminal_size};
use std::{
    fs::File,
    io::{self, BufRead, BufReader, Seek, SeekFrom, Write},
    path::Path,
};
use unicode_width::{UnicodeWidthChar, UnicodeWidthStr};

pub(super) fn show(path: &Path, fullscreen: bool) -> io::Result<()> {
    let mut reader = BufReader::new(File::open(path)?);
    let keys = if fullscreen { KeyInput::enter()? } else { None };
    let mut offsets = vec![0_u64];
    let mut first = 0;
    let mut horizontal = 0;
    let mut buffer = Vec::new();
    loop {
        let (width, height) = terminal_size();
        let width = width.min(120);
        let page_size = height.saturating_sub(4).max(1);
        let step = (width / 2).max(1);
        let mut offset = offsets[first];
        reader.seek(SeekFrom::Start(offset))?;
        let mut content = Vec::new();
        for line in first..first + page_size {
            buffer.clear();
            let bytes = reader.read_until(b'\n', &mut buffer)?;
            if bytes == 0 {
                break;
            }
            offset += bytes as u64;
            if offsets.len() == line + 1 {
                offsets.push(offset);
            }
            content.push(strip_ansi(
                &String::from_utf8_lossy(&buffer).replace('\t', "    "),
            ));
        }
        let has_more = !reader.fill_buf()?.is_empty();
        let last = first + content.len();
        let mut rows = vec![
            Line::text(&banner("Report log"), Tone::Accent, width),
            Line::text(&path.display().to_string(), Tone::Muted, width),
        ];
        if content.is_empty() {
            rows.push(Line::text("The report log is empty.", Tone::Muted, width));
        } else {
            rows.extend(
                content
                    .iter()
                    .map(|line| Line::text(skip_columns(line, horizontal), Tone::Normal, width)),
            );
        }
        let range = if content.is_empty() {
            "No lines".into()
        } else {
            format!("Lines {}–{last}", first + 1)
        };
        rows.push(Line::text(
            &format!("{range}   Column {}", horizontal + 1),
            Tone::Muted,
            width,
        ));
        let mut output = io::stderr().lock();
        if fullscreen {
            rows.truncate(height.saturating_sub(1));
            Frame::fullscreen().draw(&mut output, &rows)?;
        } else {
            for row in &rows {
                row.write(&mut output)?;
            }
        }
        let prompt = match (keys.is_some(), width) {
            (true, 56..) => "Log [↑/↓ line, ←/→ scroll, n/p page, q main menu]> ",
            (true, _) => "Log [↑↓ ←→ n/p q]> ",
            (false, 48..) => "Log [n next, p prev, h/l left/right, q main menu]> ",
            (false, _) => "Log [n/p h/l q]> ",
        };
        write!(output, "{prompt}")?;
        output.flush()?;
        drop(output);

        let key = if let Some(keys) = &keys {
            keys.read()?
        } else {
            let mut input = String::new();
            if io::stdin().read_line(&mut input)? == 0 {
                return Ok(());
            }
            match input.trim() {
                "q" => Key::Quit,
                "" | "n" => Key::NextPage,
                "p" => Key::PreviousPage,
                "h" => Key::Left,
                "l" => Key::Right,
                _ => Key::Other,
            }
        };
        match key {
            Key::Quit => return Ok(()),
            Key::Down if has_more => first += 1,
            Key::Up => first = first.saturating_sub(1),
            Key::Confirm | Key::NextPage if has_more => first = last,
            Key::PreviousPage => first = first.saturating_sub(page_size),
            Key::Left => horizontal = horizontal.saturating_sub(step),
            Key::Right if content.iter().any(|line| line.width() > horizontal + width) => {
                horizontal += step;
            }
            _ => {}
        }
    }
}

fn skip_columns(line: &str, columns: usize) -> &str {
    let mut remaining = columns;
    for (index, ch) in line.char_indices() {
        if remaining == 0 {
            return &line[index..];
        }
        remaining = remaining.saturating_sub(ch.width().unwrap_or(0));
    }
    ""
}
