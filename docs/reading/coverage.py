#!/usr/bin/env python3
"""Coverage ledger for the reading record.

Counts, per downloaded scan, how many printed pages the essays cite as
checked page images, and how many index or concordance entries exist.
It does not measure continuous reading: a page link is evidence that one
page was looked at, not that its neighbourhood was read.

Inputs   sources.csv, scan_meta.json (Archive metadata cache), index.csv,
         concordance_I.csv, concordance_II.csv, *.md in this directory.
Output   coverage.csv beside this script.
Usage    python3 docs/reading/coverage.py
"""
import csv
import pathlib
import re
from collections import defaultdict

HERE = pathlib.Path(__file__).resolve().parent
LINK = re.compile(r"details/([A-Za-z0-9_.-]+)/page/(\d+)")


def read_csv(name):
    with open(HERE / name, newline="", encoding="utf-8") as f:
        return list(csv.DictReader(f))


def page_checks():
    """scan id -> set of printed page numbers cited as page images."""
    found = defaultdict(set)
    for md in HERE.glob("*.md"):
        for scan, page in LINK.findall(md.read_text(encoding="utf-8")):
            found[scan].add(int(page))
    return found


def ranges(pages, total):
    """Complement of `pages` in 1..total, as compact 'a-b' strings."""
    out, start = [], None
    for p in range(1, total + 1):
        if p not in pages:
            start = p if start is None else start
        elif start is not None:
            out.append(f"{start}-{p - 1}" if p - 1 > start else str(start))
            start = None
    if start is not None:
        out.append(f"{start}-{total}" if total > start else str(start))
    return out


def main():
    import json
    sources = read_csv("sources.csv")
    meta = json.loads((HERE / "scan_meta.json").read_text(encoding="utf-8"))
    index = read_csv("index.csv")
    niven = {1: sum(1 for r in index if r["Volume"] == "1"),
             2: sum(1 for r in index if r["Volume"] == "2")}
    chapters = {"concordance_I.csv": len(read_csv("concordance_I.csv")),
                "concordance_II.csv": len(read_csv("concordance_II.csv"))}
    checks = page_checks()
    rows = []
    for rec in sources:
        scan = rec["Scan"].rstrip("/").split("/")[-1]
        m = meta.get(scan, {})
        total = int(m.get("imagecount") or 0)
        pages = checks.get(scan, set())
        if scan == "scientificpapers01maxwuoft":
            entries = niven[1]
        elif scan == "scientificpapers02maxwuoft":
            entries = niven[2]
        elif scan == "electricandmagne01maxwrich":
            entries = chapters["concordance_I.csv"]
        elif scan == "electricandmagne02maxwrich":
            entries = chapters["concordance_II.csv"]
        else:
            entries = 0
        unread = ranges(pages, total) if total else []
        rows.append({
            "work": rec["Volume"],
            "scan": scan,
            "date": m.get("date", ""),
            "images": total,
            "index_or_chapters": entries,
            "pages_checked_by_image": len(pages),
            "checked_pages": " ".join(str(p) for p in sorted(pages)),
            "unread_ranges": "; ".join(unread[:12]) + (" ..." if len(unread) > 12 else ""),
        })
    out = HERE / "coverage.csv"
    with open(out, "w", newline="", encoding="utf-8") as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)
    for r in rows:
        print(f"{r['work'][:38]:38s} {r['images']:>5} imgs  {r['pages_checked_by_image']:>3} checked  "
              f"{r['index_or_chapters']:>3} entries")
    print(f"wrote {out.relative_to(HERE.parent.parent)}")


if __name__ == "__main__":
    main()
