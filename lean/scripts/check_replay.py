"""Require a successful kernel replay of every FrontierB module and of the aggregate."""

from collections import Counter
from pathlib import Path
import re

LOG = Path(__file__).resolve().parent.parent / "logs"


def lines(name):
    return (LOG / name).read_text().splitlines()


def verify(label, modules):
    output = lines(label + ".log")
    replayed = [m[1] for s in output if (m := re.fullmatch(r"replaying ([\w.]+)", s))]
    if Counter(replayed) != Counter(modules) or not output[-1].startswith(f"{label} exit 0 ("):
        raise ValueError(f"{label} expected {modules} but replayed {replayed} with {output[-1:]}")
    print(f"{label} confirmed {len(modules)} modules")
    return replayed


def check():
    done = []
    for i, batch in enumerate(lines("batches.txt"), 1):
        done.extend(verify(f"leanchecker_{i:02}", batch.split()))
    done.extend(verify("leanchecker_root", ["FrontierB"]))
    if Counter(done) != Counter(["FrontierB", *lines("frontier_b_modules.txt")]):
        raise ValueError("Overall replay coverage mismatch")
    print(f"All {len(done)} FrontierB modules replayed exactly once, including the aggregate")


if __name__ == "__main__":
    check()
