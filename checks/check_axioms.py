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
         "WangSorting.SixRun.positive_coefficient",
         "WangSorting.Extensions.equal_ending_recurrence",
         "WangSorting.Extensions.two_bit_equal_ending",
         "WangSorting.Flips.volume_extremal_bound",
         "WangSorting.Flips.radius_three_many_changes",
         "WangSorting.RunDifferences.run_forward_difference",
         "WangSorting.TraceBridge.even_run_volume",
         "WangSorting.RunDifferences.slope_residual_power",
         "WangSorting.LongRun.gap_step_all",
         "WangSorting.LongRun.exact_cutoff_four",
         "WangSorting.LongRun.monotone_cutoff_four",
         "WangSorting.Extensions.one_bit_anchored_shell",
         "WangSorting.CappedExamples.radius_three_eight",
         "WangSorting.CappedExamples.radius_three_ten",
         "WangSorting.sorted_volume_of_list",
         "WangSorting.RunProfiles.marks_even_profile",
         "WangSorting.RunProfiles.jumps_odd_profile",
         "WangSorting.RunReduction.midpoint_gap",
         "WangSorting.RunReduction.nonconstant_profile",
         "WangSorting.RunReduction.reduce_to_capped_profiles",
         "WangSorting.RunReduction.cutoff_four_from_strict_core",
         "WangSorting.RunReduction.cutoff_four_from_singleton_growth",
         "WangSorting.DynamicSlope.strict_dynamic",
         "WangSorting.CoreCertificate.volume_eq",
         "WangSorting.wang_sorted_cutoff_four_radius_three",
         "WangSorting.wang_sorted_cutoff_four_radius_four",
         "WangSorting.wang_sorted_cutoff_four_radius_five",
         "WangSorting.wang_sorted_cutoff_four_radius_at_most_five",
         "WangSorting.SixRunFormal.original_volume_formula",
         "WangSorting.SixRunFormal.neutral_decomposition",
         "WangSorting.SixRunFormal.six_run_sorting",
         "WangSorting.Reflection.strict_change_witness",
         "WangSorting.RunReduction.cutoff_four_from_sharp_core",
         "WangSorting.DynamicSlope.sharp_dynamic",
         "WangSorting.DynamicSlope.alternating_squares",
         "WangSorting.wang_sorted_cutoff_four_radius_six",
         "WangSorting.wang_sorted_cutoff_four_radius_at_most_six",
         "WangSorting.CoreCertificate.sharp_six",
         "WangSorting.SixRunFormal.cyclic_six_run_sorting",
         "OMA.S_mo_491521.sixCircularRunsEvenCutoff",
         "WangSorting.SixRunFormal.cyclic_four_run_sorting",
         "OMA.S_mo_491521.fourCircularRunsEvenCutoff",
         "WangSorting.Alternating.cutoff_four_alternating_profile",
         "WangSorting.Alternating.alternating_bases",
         "WangSorting.RunReduction.outer_cutoff_four",
         "WangSorting.RunReduction.cutoff_four_of_singleton_growth",
         "WangSorting.RunReduction.cutoff_four_from_middle_profiles"}
names.update({
    "WangSorting.SecondBoundary.LowRows.ordinary_shell_as_table",
    "WangSorting.SecondBoundary.ShellCorrections.ordinary_volume_partition",
    "WangSorting.SecondBoundary.OrdinaryGap.all_layers_gap",
    "WangSorting.SecondBoundary.OrdinaryGap.boundary_ball_identity",
    "WangSorting.SecondBoundary.TripleCharge.uniform_second_charge",
    "WangSorting.SecondBoundary.Growth.singleton_gain",
    "WangSorting.SecondBoundary.DuplicationHeight.height_after_duplication",
    "WangSorting.SecondBoundary.DuplicationHeight.singleton_gain_from_old_core",
    "WangSorting.MarkedRuns.pad_affine",
    "WangSorting.MarkedRuns.step_from_height",
    "WangSorting.MarkedRuns.run_bound",
    "WangSorting.MarkedRuns.gain_affine",
    "WangSorting.MarkedRuns.terminal_slope",
    "WangSorting.MarkedRuns.transfer",
})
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
