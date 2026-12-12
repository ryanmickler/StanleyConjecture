#!/usr/bin/env python3
"""Report of the declarations of the library that contain `sorry`.

    scripts/sorry_report.py                 run `lake build` (cached builds replay their warnings) and report
    scripts/sorry_report.py --log FILE      report from the saved output of a `lake build`
    scripts/sorry_report.py --strict        also exit 1 if a declaration is unclassified or has no docstring

The compiler prints `declaration uses `sorry`` for every declaration with a `sorry` in its own
proof. This script reads those warnings, so the list is exactly the compiler's, and takes the name,
docstring and statement of each declaration from the source file. It writes `sorry-report/SORRIES.md`
and `sorry-report/sorries.json`, prints a summary, and appends it to the GitHub job summary.

Each declaration is classified from its docstring:

  external    the docstring starts with `**External` or `**Cited`, or it has a `Source:` line and no
              `Ours` line: a published result of other authors, stated in Lean and left as `sorry`
  mixed       it has a `Published` line and an `Ours` line: a published result, with our part
  ours        the docstring says `Ours, not published`
  unclassified  anything else; add one of the markers above to the docstring

The report uses an explicit `**Cited: ...**` heading or a `Source:` or `Published:` paragraph
for the citation. It falls back to a parenthesized Markdown link. The summary table uses the
docstring title when a citation is absent.
"""
import argparse
import json
import os
import re
import subprocess
import sys
import textwrap
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

WARNING = re.compile(
    r"^warning: (?P<file>\S+\.lean):(?P<line>\d+):(?P<col>\d+): declaration uses [`'‘]sorry[`'’]",
    re.M,
)
NAME = re.compile(r"[^\s:({\[⟨]+")


def parse_warnings(log: str):
    """The set of (file, line, column) positions of `declaration uses sorry`."""
    seen = []
    for m in WARNING.finditer(log):
        key = (m["file"], int(m["line"]), int(m["col"]))
        if key not in seen and (ROOT / key[0]).is_file():
            seen.append(key)
    return sorted(seen)


def namespace_at(lines, line_no):
    """The namespace in force at a line, from `namespace X`, `section` and `end` lines."""
    stack = []
    for text in lines[: line_no - 1]:
        m = re.match(r"namespace\s+(\S+)", text)
        if m:
            stack.append(m[1])
            continue
        m = re.match(r"section(\s+\S+)?\s*$", text)
        if m:
            stack.append(None)
            continue
        if re.match(r"end(\s+\S+)?\s*$", text) and stack:
            stack.pop()
    return ".".join(x for x in stack if x)


def docstring_above(lines, index):
    """The docstring that ends just above the declaration at `index` (skipping attributes)."""
    j = index - 1
    while j >= 0 and (lines[j].strip() == "" or lines[j].lstrip().startswith("@[")):
        j -= 1
    if j < 0 or not lines[j].rstrip().endswith("-/"):
        return ""
    k = j
    while k >= 0 and "/--" not in lines[k]:
        if "/-" in lines[k] and "/--" not in lines[k]:
            return ""
        k -= 1
    if k < 0:
        return ""
    text = "\n".join(lines[k : j + 1])
    return text.split("/--", 1)[1].rsplit("-/", 1)[0].strip()


def statement_from(lines, index):
    """The declaration up to its `:=`."""
    out = []
    for text in lines[index : index + 60]:
        if ":=" in text:
            out.append(text.split(":=", 1)[0].rstrip())
            break
        out.append(text.rstrip())
    return "\n".join(out).strip()


def classify(doc: str) -> str:
    stripped = doc.lstrip()
    has_ours = re.search(r"^\s*\*{0,2}Ours\b", doc, re.M) is not None
    has_published = (
        re.search(r"^\s*\*{0,2}Published\b", doc, re.M) is not None
        or re.search(r"\bPublished:", doc) is not None
        or re.search(r"^\s*\*\*Status\.?\*\*[^\n]*\bpublished\b", doc, re.M) is not None
    )
    has_source = re.search(r"^\s*\*{0,2}Source\b", doc, re.M) is not None
    if re.search(r"^\s*(\*Ours, not published|\*\*Status\.?\*\*\.?\s*Ours\b)", doc, re.M):
        return "ours"
    if stripped.startswith("**External") or stripped.startswith("**Cited"):
        return "external"
    if has_published and has_ours:
        return "mixed"
    if has_published and not has_ours:
        return "mixed" if re.search(r"through our|our dictionary|our part", doc) else "external"
    if has_source and not has_ours:
        return "external"
    return "unclassified"


def source_paragraph(doc: str) -> str:
    """Return the source or published paragraph as a single line."""
    m = re.search(r"^\s*\*\*Source[^*\n]*\*\*:?\s*(.*?)(?:\n\s*\n|\Z)", doc, re.S | re.M)
    if not m:
        m = re.search(r"^\s*Source:\s*(.*?)(?:\n\s*\n|\Z)", doc, re.S | re.M)
    if not m:
        m = re.search(
            r"^\s*(?:\*\*Published[.:]?\*\*:?|Published:)\s*(.*?)(?:\n\s*\n|\Z)",
            doc,
            re.S | re.M,
        )
    return " ".join(m[1].split()) if m else ""


def citation(doc: str) -> str:
    explicit = re.match(r"\s*\*\*Cited:\s*(.+?)\*\*", doc, re.S)
    if explicit:
        return " ".join(explicit[1].split())
    source = source_paragraph(doc)
    if source:
        return source
    link = re.search(r"\(\[([^]\n]+)\]\([^)\n]+\)", doc)
    return link[1].strip() if link else ""


def title(doc: str) -> str:
    first = doc.split("\n", 1)[0] if doc else ""
    return first.replace("**", "").strip()


def entries_from(positions):
    out = []
    for file, line, col in positions:
        lines = (ROOT / file).read_text(encoding="utf-8").split("\n")
        index = line - 1
        token = NAME.match(lines[index][col:])
        name = token[0] if token else lines[index].strip()[:40]
        ns = namespace_at(lines, line)
        full = name if name.startswith("_root_.") or not ns else f"{ns}.{name}"
        doc = docstring_above(lines, index)
        out.append(
            {
                "name": full.removeprefix("_root_."),
                "file": file,
                "line": line,
                "kind": classify(doc),
                "has_docstring": bool(doc),
                "citation": citation(doc),
                "title": title(doc),
                "statement": statement_from(lines, index),
            }
        )
    return out


def esc(text: str) -> str:
    return text.replace("|", "\\|").replace("\n", " ")


SECTIONS = [
    ("external", "Cited results of other authors"),
    ("mixed", "Published results, with our part"),
    ("ours", "Ours, unpublished"),
    ("unclassified", "Unclassified (the docstring needs a marker)"),
]


def markdown(entries, commit):
    counts = {k: sum(e["kind"] == k for e in entries) for k, _ in SECTIONS}
    files = len({e["file"] for e in entries})
    md = ["# Declarations of the library that contain `sorry`", ""]
    md.append(
        "Generated by `scripts/sorry_report.py` from the compiler warnings of `lake build`"
        + (f", at commit `{commit}`" if commit else "")
        + "."
    )
    md.append("")
    md.append(
        f"{len(entries)} declarations in {files} files: {counts['external']} cited results of other "
        f"authors, {counts['mixed']} published results with our part, {counts['ours']} ours, "
        f"{counts['unclassified']} unclassified."
    )
    md.append("")
    for kind, heading in SECTIONS:
        sel = [e for e in entries if e["kind"] == kind]
        if not sel:
            continue
        md += [f"## {heading} ({len(sel)})", "", "| Declaration | Source | Location |", "|---|---|---|"]
        for e in sel:
            what = e["citation"] or e["title"]
            if len(what) > 150:
                # Leave full links in the detailed entries and abbreviate plain text here.
                preview = re.sub(r"\[([^]\n]+)\]\([^)\n]+\)", r"\1", what)
                what = textwrap.shorten(preview, width=150, placeholder="…")
            md.append(f"| `{e['name']}` | {esc(what)} | `{e['file']}:{e['line']}` |")
        md.append("")
    md += ["## Statements", ""]
    for e in entries:
        md += [
            f"### `{e['name']}`",
            "",
            f"`{e['file']}:{e['line']}`: {e['title']}" if e["title"] else f"`{e['file']}:{e['line']}`",
            "",
            (f"Source: {e['citation']}" if e["citation"] else ""),
            "",
            "<details><summary>Lean statement</summary>",
            "",
            "```lean",
            e["statement"],
            "```",
            "",
            "</details>",
            "",
        ]
    return "\n".join(md)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--log", help="saved output of `lake build` (default: run `lake build`)")
    ap.add_argument("--out", default="sorry-report", help="output directory (default: sorry-report)")
    ap.add_argument("--strict", action="store_true", help="exit 1 on an unclassified or undocumented declaration")
    args = ap.parse_args()
    os.chdir(ROOT)

    if args.log:
        log = Path(args.log).read_text(encoding="utf-8", errors="replace")
    else:
        run = subprocess.run(["lake", "build"], capture_output=True, text=True, errors="replace")
        log = run.stdout + run.stderr
        if run.returncode != 0:
            sys.stderr.write(log[-4000:])
            sys.exit("sorry_report: `lake build` failed")

    entries = entries_from(parse_warnings(log))
    commit = os.environ.get("GITHUB_SHA", "")
    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    (out / "SORRIES.md").write_text(markdown(entries, commit) + "\n", encoding="utf-8")
    (out / "sorries.json").write_text(json.dumps(entries, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")

    counts = {k: sum(e["kind"] == k for e in entries) for k, _ in SECTIONS}
    undocumented = [e for e in entries if not e["has_docstring"]]
    summary = (
        f"{len(entries)} declarations with sorry: {counts['external']} cited, {counts['mixed']} "
        f"published with our part, {counts['ours']} ours, {counts['unclassified']} unclassified. "
        f"Written to {out}/SORRIES.md and {out}/sorries.json."
    )
    print(summary)
    for e in entries:
        if e["kind"] == "unclassified" or not e["has_docstring"]:
            print(f"  needs a docstring marker: {e['name']} ({e['file']}:{e['line']})")
    step_summary = os.environ.get("GITHUB_STEP_SUMMARY")
    if step_summary:
        with open(step_summary, "a", encoding="utf-8") as fh:
            fh.write((out / "SORRIES.md").read_text(encoding="utf-8").split("## Statements")[0])
    if args.strict and (counts["unclassified"] or undocumented):
        sys.exit(1)


if __name__ == "__main__":
    main()
