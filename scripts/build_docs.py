#!/usr/bin/env python3
"""Build the StanleyConj API in a fresh Pages directory after lake build."""

import argparse
from contextlib import closing
from html import escape
import json
import os
from pathlib import Path
import shutil
import sqlite3
import subprocess
import tempfile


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


def build(docgen: Path, work: Path, site: Path) -> None:
    database = work / "api-docs.db"
    # In doc-gen4 v4.33.1 genCore loads the umbrella once, selecting modules by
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

    # doc-gen4 uses relative URLs for imports in the HTML and the index.
    # Forward dependency pages to the hosted API without copying Mathlib.
    external = index["modules"].keys() - modules
    for name in external:
        path = name.replace(".", "/") + ".html"
        redirect(api / path, "https://leanprover-community.github.io/mathlib4_docs/" + path)

    shutil.copytree("docs", site)
    shutil.copytree(api, site / "docs")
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
