"""Master integrity gate for Library-local-problems static site and checks."""

from __future__ import annotations

import json
import pathlib
import re
import subprocess
import sys
from html.parser import HTMLParser
from urllib.parse import unquote

ROOT = pathlib.Path(__file__).resolve().parent.parent

CHAPTERS = [
    ("01-airy", "airy_parametrix", "check_01_airy.py"),
    ("02-bessel", "bessel_parametrix", "check_02_bessel.py"),
    ("03-parabolic-cylinder", "parabolic_cylinder_parametrix", "check_03_parabolic_cylinder.py"),
    ("04-confluent-hypergeometric", "confluent_hypergeometric_parametrix", "check_04_confluent_hypergeometric.py"),
    ("05-painleve-ii", "painleve_ii_parametrix", "check_05_painleve_ii.py"),
    ("06-painleve-v", "painleve_v_parametrix", "check_06_painleve_v.py"),
    ("07-painleve-xxxiv", "painleve_xxxiv_parametrix", "check_07_painleve_xxxiv.py"),
    ("11-painleve-i", "painleve_i_parametrix", "check_11_painleve_i.py"),
    ("13-painleve-iv", "painleve_iv_parametrix", "check_13_painleve_iv.py"),
    ("15-pearcey", "pearcey_parametrix", "check_15_pearcey.py"),
    ("16-general-meijer-g", "general_meijer_g_parametrix", "check_16_general_meijer_g.py"),
    ("17-tacnode", "tacnode_parametrix", "check_17_tacnode.py"),
    ("18-hard-edge-painleve-iii", "hard_edge_painleve_iii_parametrix", "check_18_hard_edge_painleve_iii.py"),
    ("19-birth-of-a-cut-hermite", "birth_of_a_cut_hermite_parametrix", "check_19_birth_of_a_cut_hermite.py"),
    ("20-inhomogeneous-painleve-ii", "inhomogeneous_painleve_ii_parametrix", "check_20_inhomogeneous_painleve_ii.py"),
    ("21-gauss-hypergeometric", "gauss_hypergeometric_parametrix", "check_21_gauss_hypergeometric.py"),
    ("22-hard-edge-pearcey", "hard_edge_pearcey_parametrix", "check_22_hard_edge_pearcey.py"),
    ("23-hard-edge-tacnode", "hard_edge_tacnode_parametrix", "check_23_hard_edge_tacnode.py"),
    ("24-painleve-iv-3x3", "painleve_iv_3x3_parametrix", "check_24_painleve_iv_3x3.py"),
]

DRAFT_RE = re.compile(r"\b(?:wait:|TODO|FIXME|XXX)\b")
NOINDEX_RE = re.compile(
    r'<meta\s+[^>]*name=["\']robots["\'][^>]*content=["\'][^"\']*noindex[^"\']*["\']',
    re.I,
)
NOINDEX_RE_ALT = re.compile(
    r'<meta\s+[^>]*content=["\'][^"\']*noindex[^"\']*["\'][^>]*name=["\']robots["\']',
    re.I,
)


class HTMLIndexParser(HTMLParser):
    """Collect outgoing links/assets and static anchor targets (id/name) in an HTML file."""

    def __init__(self) -> None:
        super().__init__()
        self.links: list[tuple[str, dict[str, str | None]]] = []
        self.anchors: set[str] = set()

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        attr_map = dict(attrs)
        for key in ("id", "name"):
            val = attr_map.get(key)
            if val:
                self.anchors.add(val)
        if tag in ("a", "link"):
            href = attr_map.get("href")
            if href:
                self.links.append((href, attr_map))
        elif tag in ("script", "img"):
            src = attr_map.get("src")
            if src:
                self.links.append((src, attr_map))


def strip_non_prose_html(html: str) -> str:
    html = re.sub(r"<(script|style|pre|code)\b[^>]*>.*?</\1>", "", html, flags=re.S | re.I)
    html = re.sub(r"<!--.*?-->", "", html, flags=re.S)
    html = re.sub(r"<[^>]+>", " ", html)
    return html


def get_anchors(html_path: pathlib.Path, anchor_cache: dict[pathlib.Path, set[str]]) -> set[str]:
    resolved = html_path.resolve()
    if resolved not in anchor_cache:
        parser = HTMLIndexParser()
        parser.feed(resolved.read_text(encoding="utf-8"))
        anchor_cache[resolved] = parser.anchors
    return anchor_cache[resolved]


def _is_dynamic_js_anchor(attrs: dict[str, str | None]) -> bool:
    return any(k.startswith("data-open-") for k in attrs)


def check_links(
    html_path: pathlib.Path,
    html: str,
    errors: list[str],
    anchor_cache: dict[pathlib.Path, set[str]],
) -> None:
    parser = HTMLIndexParser()
    parser.feed(html)
    anchor_cache[html_path.resolve()] = parser.anchors

    rel = html_path.relative_to(ROOT)
    for raw, attrs in parser.links:
        if raw.startswith(("http://", "https://", "mailto:", "data:")):
            continue

        path_part, has_hash, frag_raw = raw.partition("#")
        frag = unquote(frag_raw) if has_hash else ""
        target_rel = unquote(path_part.split("?", 1)[0])

        if target_rel:
            target = (html_path.parent / target_rel).resolve()
            if not target.exists():
                errors.append(f"Broken link in {rel}: {raw} -> {target}")
                continue
        else:
            target = html_path.resolve()

        if has_hash and frag:
            if not target_rel and _is_dynamic_js_anchor(attrs):
                continue
            if target.suffix.lower() in (".html", ".htm"):
                target_anchors = get_anchors(target, anchor_cache)
                if frag not in target_anchors:
                    errors.append(
                        f"Broken anchor in {rel}: {raw} (#{frag} not found in {target.relative_to(ROOT)})"
                    )


def check_html_file(
    html_path: pathlib.Path,
    is_chapter: bool,
    errors: list[str],
    anchor_cache: dict[pathlib.Path, set[str]],
    *,
    require_katex: bool = True,
    production: bool = False,
) -> None:
    if not html_path.exists():
        errors.append(f"Missing HTML file: {html_path.relative_to(ROOT)}")
        return
    html = html_path.read_text(encoding="utf-8")
    rel = html_path.relative_to(ROOT)

    if '<meta name="color-scheme" content="light dark">' not in html:
        errors.append(f'{rel}: missing <meta name="color-scheme" content="light dark">')
    required_assets = ["assets/style.css", "assets/site.js"]
    if require_katex:
        required_assets.append("katex@0.16.11")
    for needle in required_assets:
        if needle not in html:
            errors.append(f"{rel}: missing reference to {needle}")

    if production and (NOINDEX_RE.search(html) or NOINDEX_RE_ALT.search(html)):
        errors.append(f'{rel}: production check failed — contains <meta name="robots" content="...noindex...">')

    check_links(html_path, html, errors, anchor_cache)

    # Check draft markers
    m = DRAFT_RE.search(html)
    if m:
        errors.append(f"{rel}: draft marker found: {m.group(0)!r}")

    # Check balanced $$ and $ in prose
    prose = strip_non_prose_html(html)
    dd_count = prose.count("$$")
    if dd_count % 2 != 0:
        errors.append(f"{rel}: unbalanced '$$' count ({dd_count})")
    prose_no_dd = prose.replace("$$", "")
    # Ignore literal escaped \$ if any
    prose_no_dd = prose_no_dd.replace("\\$", "")
    d_count = prose_no_dd.count("$")
    if d_count % 2 != 0:
        errors.append(f"{rel}: unbalanced '$' count ({d_count})")

    if is_chapter and "orient-diff" not in html and "lit-diff-notice" not in html:
        errors.append(f"{rel}: missing .orient-diff or .lit-diff-notice block")
    if is_chapter and "lit-equiv-card" not in html:
        errors.append(f"{rel}: missing .lit-equiv-card block")


def check_degenerations(errors: list[str]) -> None:
    """Data of the degeneration scheme: ids, links, references, and the section of each chapter."""
    degen_js = ROOT / "assets" / "degenerations.js"
    degen_html = ROOT / "degenerations.html"
    if not degen_js.exists() or not degen_html.exists():
        return

    src = degen_js.read_text(encoding="utf-8")
    start = src.index("window.LLP_DEGENERATIONS = ") + len("window.LLP_DEGENERATIONS = ")
    data, _ = json.JSONDecoder().raw_decode(src[start:])
    nodes, edges = data["nodes"], data["edges"]
    bib = set(re.findall(r"(?m)^@\w+\{(\w+),", (ROOT / "bib" / "references.bib").read_text(encoding="utf-8")))
    page = degen_html.read_text(encoding="utf-8")

    folders = {n["href"].split("/")[1] for n in nodes.values()}
    if folders != {c[0] for c in CHAPTERS}:
        errors.append(f"degenerations.js: chapters differ from CHAPTERS: {folders ^ {c[0] for c in CHAPTERS}}")
    for key, n in nodes.items():
        path, _, anchor = n["href"].partition("#")
        html = (ROOT / path).read_text(encoding="utf-8")
        if anchor and f'id="{anchor}"' not in html:
            errors.append(f"degenerations.js: node {key}: no element with id {anchor}")
    if [e["n"] for e in edges] != list(range(1, len(edges) + 1)):
        errors.append("degenerations.js: arrows are not numbered 1, 2, 3, ...")
    for e in edges:
        for end in ("from", "to"):
            if e[end] not in nodes:
                errors.append(f"degenerations.js: arrow {e['n']}: unknown node {e[end]}")
        if e["type"] not in data["types"] or e["ev"] not in data["evidence"]:
            errors.append(f"degenerations.js: arrow {e['n']}: unknown type or evidence")
        for r in e["refs"]:
            if r not in bib:
                errors.append(f"degenerations.js: arrow {e['n']}: {r} not in references.bib")
            if f'id="ref-{r}"' not in page:
                errors.append(f"degenerations.html: reference {r} missing")
            for end in ("from", "to"):
                ch = nodes[e[end]]["href"].split("/")[1]
                refs = (ROOT / "chapters" / ch / "index.html").read_text(encoding="utf-8").split('class="ref-list"')[-1]
                if f"[{r}]" not in refs:
                    errors.append(f"chapters/{ch}: reference {r} of arrow {e['n']} missing")
    for folder, _stem, _py in CHAPTERS:
        html = (ROOT / "chapters" / folder / "index.html").read_text(encoding="utf-8")
        if "<!-- DEGENERATIONS-HIDDEN" in html:
            continue
        for needle in ('id="degenerations"', f'data-degen-chapter="{folder[:2]}"', "assets/degenerations.js", 'href="#degenerations"'):
            if needle not in html:
                errors.append(f"chapters/{folder}/index.html: missing {needle}")
        if html.find("assets/degenerations.js") > html.find("assets/site.js"):
            errors.append(f"chapters/{folder}/index.html: degenerations.js must come before site.js")


def main() -> int:
    errors: list[str] = []
    anchor_cache: dict[pathlib.Path, set[str]] = {}
    skip_py = "--skip-py" in sys.argv
    production = "--production" in sys.argv

    # 1. Lean files only inside lean/
    for p in ROOT.rglob("*"):
        name_l = p.name.lower()
        if (ROOT / "lean") in p.parents:
            continue
        if p.is_file() and (name_l.endswith(".lean") or name_l.startswith("lakefile")):
            errors.append(f"Lean file outside lean/: {p.relative_to(ROOT)}")

    # 2. Production robots.txt gate
    if production:
        robots_txt = ROOT / "robots.txt"
        if robots_txt.exists():
            r_content = robots_txt.read_text(encoding="utf-8")
            if re.search(r"(?mi)^\s*Disallow:\s*/\s*$", r_content):
                errors.append("robots.txt: production check failed — contains 'Disallow: /'")

    # 3. README and non-chapter HTML pages
    readme = ROOT / "README.md"
    if not readme.exists():
        errors.append("Missing README.md")
    root_index = ROOT / "index.html"
    check_html_file(root_index, is_chapter=False, errors=errors, anchor_cache=anchor_cache, production=production)
    check_html_file(ROOT / "lean" / "index.html", is_chapter=False, errors=errors, anchor_cache=anchor_cache, production=production)
    check_html_file(ROOT / "cite.html", is_chapter=False, errors=errors, anchor_cache=anchor_cache, production=production)
    check_html_file(ROOT / "models.html", is_chapter=False, errors=errors, anchor_cache=anchor_cache, production=production)
    check_html_file(ROOT / "genesis.html", is_chapter=False, errors=errors, anchor_cache=anchor_cache, production=production)
    check_html_file(
        ROOT / "bib" / "index.html",
        is_chapter=False,
        errors=errors,
        anchor_cache=anchor_cache,
        require_katex=False,
        production=production,
    )
    degen_page = ROOT / "degenerations.html"
    if degen_page.exists():
        check_html_file(degen_page, is_chapter=False, errors=errors, anchor_cache=anchor_cache, production=production)
        check_degenerations(errors)
    if root_index.exists():
        rtxt = root_index.read_text(encoding="utf-8")
        for needle in ("Pearcey", "Tacnode", "General Meijer-G"):
            if needle not in rtxt:
                errors.append(f"index.html: missing higher-rank chapter marker {needle!r}")

    # 4. All chapters: HTML, links + anchors, balanced math, literature notices/cards, draft markers
    for folder, _stem, py_name in CHAPTERS:
        ch_dir = ROOT / "chapters" / folder
        html_path = ch_dir / "index.html"

        check_html_file(html_path, is_chapter=True, errors=errors, anchor_cache=anchor_cache, production=production)

        # 5. Run verification script
        py_path = ROOT / "checks" / py_name
        if not py_path.exists():
            errors.append(f"Missing check script: {py_path.relative_to(ROOT)}")
        elif not skip_py:
            proc = subprocess.run(
                [sys.executable, str(py_path)],
                cwd=str(ROOT),
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
            )
            if proc.returncode != 0:
                errors.append(f"{py_name} FAILED (rc={proc.returncode}):\n{proc.stderr[-600:]}\n{proc.stdout[-600:]}")
            else:
                print(f"[PASS] {py_name} (rc=0)")

    if not skip_py and (ROOT / "checks" / "check_degenerations.py").exists():
        proc = subprocess.run(
            [sys.executable, str(ROOT / "checks" / "check_degenerations.py")],
            cwd=str(ROOT),
            capture_output=True,
            text=True,
        )
        if proc.returncode != 0:
            errors.append(f"check_degenerations.py FAILED:\n{proc.stderr[-600:]}")
        else:
            print("[PASS] check_degenerations.py (rc=0)")

    if errors:
        print("\nINTEGRITY CHECK FAILED:")
        for e in errors:
            print("  -", e)
        return 1

    print("\nALL SITE INTEGRITY CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
