-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.CrossedStripDefects.HardinA229530Strip

open D5.S3.StatisticalMechanics.Potts.CrossedStripDefects

private theorem hardinA229530_count_eq (n : ℕ) :
    HardinA229530Target.a n = HardinA229530Strip.a n := by
  rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  simpa only [hardinA229530_count_eq] using HardinA229530Strip.result n
