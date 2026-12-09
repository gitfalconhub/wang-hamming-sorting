"""Check the axioms of the named release theorems in Lean's audit output."""
import re
import sys
from pathlib import Path

names = {"WangSorting.wang_sorted_cutoff_two", "OMA.S_mo_491521.fixedWeightCutoffTwo",
         "WangSorting.Four.word_insertion",
         "WangSorting.wang_sorted_cutoff_four_radius_two",
         "WangSorting.wang_sorted_cutoff_four_small_radius",
         "OMA.S_mo_491521.fixedWeightCutoffFourSmallRadius",
         "WangSorting.Extensions.two_bit_recurrence",
         "WangSorting.Flips.odd_midpoint_equal",
         "WangSorting.Flips.sorted_volume_large_cutoff",
         "WangSorting.SixRun.positive_coefficient"}
allowed = {"propext", "Classical.choice", "Quot.sound"}
seen = set()
for name, value in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",
                              Path(sys.argv[1]).read_text()):
    axioms = {s.strip() for s in value.split(",") if s.strip()}
    if not axioms <= allowed:
        raise SystemExit(f"{name}: unexpected axioms {axioms - allowed}")
    seen.add(name)
if names - seen:
    raise SystemExit(f"Missing kernel audit for {sorted(names - seen)}")
print(f"Verified axiom lists for {len(names)} release theorems")
