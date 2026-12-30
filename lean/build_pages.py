"""Rebuild the pages in lean/src/, SHA256SUMS and the zip from the Lean files in this folder.

Run `python lean/build_pages.py` after changing a Lean file. Every declaration gets an anchor with
its name, and every line an anchor `L<number>`.
"""

from __future__ import annotations

import hashlib
import html
import pathlib
import re
import shutil
import zipfile

HERE = pathlib.Path(__file__).resolve().parent
SRC = HERE / "src"
ZIP = HERE / "LocalParametrices-lean.zip"

DECL = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|public|noncomputable|protected)\s+)*"
    r"(?:theorem|lemma|def|structure|abbrev)\s+([^\s({\[:]+)"
)
KEYWORDS = re.compile(
    r"(?<![\w.'])(theorem|lemma|def|structure|abbrev|noncomputable|private|public|import|module|"
    r"namespace|end|section|open|scoped|variable|where|by|have|obtain|refine|exact|rw|simp|simpa|"
    r"if|then|else|fun|match|with|from|show|let|set|omit|in)(?![\w'])"
)

PAGE = """<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <meta name="color-scheme" content="light dark">
  <script>
    (function () {{
      try {{
        var s = localStorage.getItem("color-scheme");
        if (s === "light" || s === "dark") {{
          document.querySelector('meta[name="color-scheme"]').content = s;
        }}
      }} catch (_e) {{}}
    }})();
  </script>
  <title>{name} — Lean source — Library of Local Parametrices</title>
  <link rel="stylesheet" href="{up}assets/style.css?v=12">
  <link rel="stylesheet" href="{up}assets/lean.css?v=1">
</head>
<body>
  <header class="site-header">
    <div class="header-left">
      <a class="site-brand" href="{up}index.html">Library of <span>Local Parametrices</span></a>
      <span class="header-sep">/</span>
      <span class="breadcrumb"><a href="{up}lean/index.html">Lean</a> · {name}</span>
    </div>
    <div class="header-actions">
      <a class="btn btn-primary" href="{up}lean/{name}" download>Download .lean</a>
      <button id="theme-toggle" class="btn theme-toggle" type="button" aria-label="Switch between light and dark theme" title="Light / dark theme">
        <svg class="icon-to-dark" viewBox="0 0 24 24" width="17" height="17" fill="currentColor" aria-hidden="true"><path d="M20.5 14.2A8.6 8.6 0 0 1 9.8 3.5a.6.6 0 0 0-.8-.7 9.6 9.6 0 1 0 12.2 12.2.6.6 0 0 0-.7-.8z"/></svg>
        <svg class="icon-to-light" viewBox="0 0 24 24" width="17" height="17" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" aria-hidden="true"><circle cx="12" cy="12" r="4.2"/><path d="M12 2.5v2.2M12 19.3v2.2M2.5 12h2.2M19.3 12h2.2M5.3 5.3l1.5 1.5M17.2 17.2l1.5 1.5M5.3 18.7l1.5-1.5M17.2 6.8l1.5-1.5"/></svg>
      </button>
    </div>
  </header>
  <main class="lean-source-wrap">
    <pre class="lean-source">{code}</pre>
  </main>
  <script src="{up}assets/site.js?v=9"></script>
</body>
</html>
"""


def lean_files() -> list[pathlib.Path]:
    return sorted((HERE / "LocalParametrices").rglob("*.lean")) + [
        HERE / "LocalParametrices.lean",
        HERE / "Certificate.lean",
    ]


def highlight(text: str) -> str:
    return KEYWORDS.sub(r'<span class="lk">\1</span>', html.escape(text, quote=False))


def render(source: str) -> str:
    out, depth = [], 0
    for number, line in enumerate(source.splitlines(), 1):
        decl = DECL.match(line) if depth == 0 else None
        pieces, pos, comment = [], 0, depth > 0
        # Split the line into code and comments. Block comments may nest.
        for token in re.finditer(r"/-|-/|--", line):
            if token.group() == "/-":
                if depth == 0:
                    pieces.append(highlight(line[pos:token.start()]))
                    pos, comment = token.start(), True
                depth += 1
            elif token.group() == "-/" and depth > 0:
                depth -= 1
                if depth == 0:
                    text = html.escape(line[pos:token.end()], quote=False)
                    pieces.append(f'<span class="lc">{text}</span>')
                    pos, comment = token.end(), False
            elif token.group() == "--" and depth == 0:
                pieces.append(highlight(line[pos:token.start()]))
                pos, comment = token.start(), True
                break
        rest = line[pos:]
        if rest:
            pieces.append(f'<span class="lc">{html.escape(rest, quote=False)}</span>' if comment else highlight(rest))
        anchor = f'<a id="{html.escape(decl.group(1))}"></a>' if decl else ""
        out.append(f'<span class="ln" id="L{number}">{anchor}<a class="no" href="#L{number}">{number}</a>{"".join(pieces)}</span>')
    return "\n".join(out)


def main() -> None:
    if SRC.exists():
        shutil.rmtree(SRC)
    for path in lean_files():
        name = path.relative_to(HERE).as_posix()
        target = (SRC / name).with_suffix(".html")
        target.parent.mkdir(parents=True, exist_ok=True)
        up = "../" * (len(target.relative_to(HERE).parts))
        target.write_text(
            PAGE.format(name=name, up=up, code=render(path.read_text(encoding="utf-8"))), encoding="utf-8"
        )

    project = lean_files() + [HERE / n for n in ("lakefile.toml", "lake-manifest.json", "lean-toolchain")]
    sums = "".join(
        f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.relative_to(HERE).as_posix()}\n" for p in project
    )
    (HERE / "SHA256SUMS").write_text(sums, encoding="utf-8")

    extra = [HERE / n for n in ("README.md", "LICENSE", "SHA256SUMS", "certificate.txt") if (HERE / n).exists()]
    with zipfile.ZipFile(ZIP, "w", zipfile.ZIP_DEFLATED) as archive:
        for p in project + extra:
            info = zipfile.ZipInfo("LocalParametrices/" + p.relative_to(HERE).as_posix(), (2026, 12, 26, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o644 << 16
            archive.writestr(info, p.read_bytes())


if __name__ == "__main__":
    main()
