-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.CrossedStripDefects.HardinA229530Strip

open D5.S3.StatisticalMechanics.Potts.CrossedStripDefects
open D5.S3.StatisticalMechanics.Potts.StripDefects
open D5.S3.Combinatorics.TraceAvoidingArrays

private theorem hardinA229530_tailDefects_eq {q k : ℕ}
    (H V : Finset (Fin k × Fin k)) (r : HardinA229530Target.Row q k)
    (rs : List (HardinA229530Target.Row q k)) :
    HardinA229530Target.tailDefects H V r rs = DefectTransfer.tailDefects H V r rs := by
  induction rs generalizing r with
  | nil => rfl
  | cons t ts ih =>
      simp only [HardinA229530Target.tailDefects, DefectTransfer.tailDefects,
        HardinA229530Target.bondDefects, DefectTransfer.bondDefects, ih]

private theorem hardinA229530_defects_eq {q k : ℕ}
    (H V : Finset (Fin k × Fin k)) (rs : List (HardinA229530Target.Row q k)) :
    HardinA229530Target.defects H V rs = DefectTransfer.defects H V rs := by
  cases rs with
  | nil => rfl
  | cons r rs =>
      simp only [HardinA229530Target.defects, DefectTransfer.defects,
        HardinA229530Target.bondDefects, DefectTransfer.bondDefects, hardinA229530_tailDefects_eq]

private theorem hardinA229530_count_eq (n : ℕ) :
    HardinA229530Target.a n = HardinA229530Strip.a n := by
  have horizontal_eq : HardinA229530Target.horizontal = HardinA229530Strip.horizontal := rfl
  have between_eq : HardinA229530Target.between = HardinA229530Strip.between := rfl
  unfold HardinA229530Target.a HardinA229530Strip.a
  -- The two filters carry different decidability instances. `congr` reduces the
  -- equality to the two predicates and closes the instance goal by subsingletons.
  congr 2
  simp only [horizontal_eq, between_eq, hardinA229530_defects_eq,
    HardinA229530Target.canonical, HardinA233177Canonical.Canonical]

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  simpa only [hardinA229530_count_eq] using HardinA229530Strip.result n
