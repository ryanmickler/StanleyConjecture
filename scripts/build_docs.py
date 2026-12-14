#!/usr/bin/env python3
"""Build the StanleyConj API in a fresh Pages directory after lake build."""

import argparse
from contextlib import closing
from html import escape
import json
import os
from pathlib import Path
import re
import shutil
import sqlite3
import subprocess
import tempfile
from urllib.parse import unquote


def redirect(page: Path, target: str) -> None:
    """Keep relative links from both the HTML and the search index working."""
    page.parent.mkdir(parents=True, exist_ok=True)
    url = escape(target, quote=True)
    page.write_text(
        '<!doctype html><meta charset="utf-8"><title>Lean API</title>\n'
        f'<meta http-equiv="refresh" content="0; url={url}">\n'
        f'<a href="{url}">Open the documentation</a>\n',
        encoding="utf-8",
    )


def install_guides(site: Path, declarations: dict, source: str) -> None:
    """Keep doc-gen4's search, navigation and theme around the project index."""
    def repo_url(path: str) -> str:
        if not Path(path.split("#", 1)[0]).is_file():
            raise SystemExit(f"Missing guide reference: {path}")
        return escape(source + path)

    def link(match: re.Match) -> str:
        kind, target = match.groups()
        if kind == "repo":
            url = repo_url(target)
        else:
            # docLink includes the actual module path and encoded declaration ID.
            if target not in declarations:
                raise SystemExit(f"Missing Lean declaration in proof guides: {target}")
            href = declarations[target]["docLink"]
            path, _, anchor = href.partition("#")
            page = (site / "docs" / unquote(path)).read_text(encoding="utf-8")
            if not anchor or f'id="{escape(unquote(anchor))}"' not in page:
                raise SystemExit(f"Missing proof guide anchor: {href}")
            url = escape(href)
        return f'href="{url}"'

    template = Path("scripts/docs_index.html").read_text(encoding="utf-8")
    guides = re.sub(r'href="(lean|repo):([^"]+)"', link, template)
    index = site / "docs/index.html"
    page = index.read_text(encoding="utf-8")
    before, _, rest = page.partition("<main>")
    stock, end, after = rest.partition("</main>")
    if not end or "<title>Index</title>" not in before:
        raise SystemExit("Unexpected doc-gen4 index layout. Check the proof guide template.")
    before = before.replace(
        "<title>Index</title>",
        '<title>Stanley’s conjectures in Lean 4</title><link rel="stylesheet" href="../guides.css">',
    )
    # Keep the generator's link to the exact Lean revision below the guides.
    credits = stock.partition("</h1>")[2]
    index.write_text(f'{before}<main class="guides">{guides}{credits}</main>{after}', encoding="utf-8")

    # Publish the self-contained explorer under its original name. Its sibling notes stay on
    # GitHub.
    explorer = Path("notes/stanley_8_5/canonical_diagram/explorer.html")
    html = re.sub(
        r'href="([^"/]+\.md)"',
        lambda m: f'href="{repo_url(f"{explorer.parent.as_posix()}/{m[1]}")}"',
        explorer.read_text(encoding="utf-8"),
    )
    (site / "stanley_honeycomb_explorer.html").write_text(html, encoding="utf-8")


def install_import_redirects(api: Path, external: set[str]) -> None:
    """Link imported Axiom Math modules to their pinned sources and Mathlib to its API."""
    manifest = json.loads(Path("lake-manifest.json").read_text(encoding="utf-8"))
    packages = {pkg["name"]: pkg for pkg in manifest["packages"]}
    roots = {
        "EnumerativeCombinatorics": "EnumerativeCombinatorics",
        "StacksCore": "Stacks",
        "StacksFrontier": "Stacks",
        "Stacks": "Stacks",
    }
    for name in external:
        stem = name.replace(".", "/")
        package = roots.get(name.split(".", 1)[0])
        if package:
            pkg = packages[package]
            relative = stem + ".lean"
            if not (Path(manifest["packagesDir"]) / package / relative).is_file():
                raise SystemExit(f"Missing dependency source for {name}")
            target = f"{pkg['url'].removesuffix('.git')}/blob/{pkg['rev']}/{relative}"
        else:
            target = f"https://leanprover-community.github.io/mathlib4_docs/{stem}.html"
        redirect(api / (stem + ".html"), target)


def build(docgen: Path, work: Path, site: Path) -> None:
    database = work / "api-docs.db"
    # In doc-gen4 v4.34.0-rc2 genCore loads the umbrella once, selecting modules by
    # prefix. The :docs facet would schedule a job for every transitive import.
    subprocess.run([docgen, "bibPrepass", "--build", work, "--none"], check=True)
    subprocess.run(
        ["lake", "env", docgen, "genCore", "--build", work, "StanleyConj", database.name],
        check=True,
    )

    # genCore leaves the per-module GitHub source URLs empty. Supply them all
    # from one revision before fromDb renders the links with line ranges.
    repo = os.environ.get("GITHUB_REPOSITORY", "ryanmickler/StanleyConjecture")
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    source = f"https://github.com/{repo}/blob/{revision}/"
    with closing(sqlite3.connect(database)) as db, db:
        modules = {row[0] for row in db.execute("SELECT name FROM modules")}
        expected = {"StanleyConj"} | {
            ".".join(p.with_suffix("").parts) for p in Path("StanleyConj").rglob("*.lean")
        }
        if modules != expected:
            raise SystemExit(f"Check StanleyConj.lean imports. Module mismatch: {sorted(expected ^ modules)}")
        db.execute("UPDATE modules SET source_url = ? || replace(name, '.', '/') || '.lean'", (source,))

    # Without a root argument fromDb renders only the modules in this database.
    subprocess.run([docgen, "fromDb", "--build", work, database], check=True)
    api = work / "doc"
    index = json.loads((api / "declarations/declaration-data.bmp").read_text(encoding="utf-8"))
    if not index["declarations"]:
        raise SystemExit("Empty declaration search index")
    for name in modules:
        page = api / (name.replace(".", "/") + ".html")
        if name not in index["modules"] or source not in page.read_text(encoding="utf-8"):
            raise SystemExit(f"Missing module or GitHub source link for {name}")

    # doc-gen4 uses relative URLs for imports in both the HTML and the search index.
    external = index["modules"].keys() - modules
    install_import_redirects(api, external)

    shutil.copytree("docs", site)
    shutil.copytree(api, site / "docs")
    install_guides(site, index["declarations"], source)
    redirect(site / "index.html", "docs/")
    print(f"Built {len(modules)} modules, {len(index['declarations'])} declarations, "
          f"{len(external)} external imports.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("docgen", type=Path, help="doc-gen4 executable matching lean-toolchain")
    parser.add_argument("site", type=Path, help="new output directory")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        build(args.docgen.resolve(), Path(tmp), args.site)
