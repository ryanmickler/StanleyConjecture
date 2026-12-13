#!/usr/bin/env python3
"""Replay one of the disjoint CI shards from the project root after lake build."""

import argparse
import os
from pathlib import Path
import subprocess


LIB = Path(".lake/build/lib/lean")
ROOT = Path("StanleyConj")


def modules() -> list[str]:
    """Check the build against the source tree, including the umbrella module."""
    sources = {ROOT.with_suffix(".lean"), *ROOT.rglob("*.lean")}
    expected = {p.with_suffix(".olean") for p in sources}
    built = {p.relative_to(LIB) for p in (LIB / ROOT).rglob("*.olean")}
    if (LIB / "StanleyConj.olean").is_file():
        built.add(ROOT.with_suffix(".olean"))
    if missing := expected - built:
        raise SystemExit("Missing compiled modules: " + ", ".join(map(str, sorted(missing))))
    # Include extra objects from the build just as leanchecker StanleyConj does.
    return sorted(".".join(p.with_suffix("").parts) for p in built)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("index", type=int, help="zero-based shard index")
    parser.add_argument("count", type=int, help="total number of shards")
    parser.add_argument("--list", action="store_true", help="print the assignment without replay")
    args = parser.parse_args()
    names = modules()
    if not 0 <= args.index < args.count <= len(names):
        parser.error("expected 0 <= index < count <= number of modules")
    shard = names[args.index::args.count]
    if args.list:
        print(*shard, sep="\n")
        return

    # Use exactly the library trees unpacked from the build job, without a
    # second Lake checkout or a fallback to another revision's build cache.
    libs = [LIB, *sorted(Path(".lake/packages").glob("*/.lake/build/lib/lean"))]
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, libs)), LEAN_NUM_THREADS="1")
    driver = Path(__file__).with_name("Replay.lean")
    for i, name in enumerate(shard, start=1):
        print(f"[{i}/{len(shard)}] Replaying {name}", flush=True)
        # Exit after each module so imported environments cannot accumulate.
        subprocess.run(["lean", "-j1", driver], env=dict(env, REPLAY_MODULE=name), check=True)
    print(f"Replayed {len(shard)} of {len(names)} modules.")


if __name__ == "__main__":
    main()
