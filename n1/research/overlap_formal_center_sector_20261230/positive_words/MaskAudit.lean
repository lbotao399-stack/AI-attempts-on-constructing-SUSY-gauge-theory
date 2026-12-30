import Mask
open PeriodMask

-- The six coordinate planes certify ordering of the packed periods.
example : [wedge 1 2, wedge 1 4, wedge 1 8, wedge 2 4, wedge 2 8, wedge 4 8] =
    [1,2,4,8,16,32] := by decide
example : [pf (1+32),pf (2+16),pf (4+8),pf (1+2),pf 0] = [1,1,1,0,0] := by decide
example : independent 15 15 = false ∧ independent 0 3 = false ∧
    independent 3 12 = true ∧ containsAP 3 12 = true ∧ wedge 3 12 = 30 := by decide
example : containsAP 1 15 = true ∧ wedge 1 15 = 7 ∧ containsAP 1 2 = false := by decide
example : Generated false 1 ∧ Generated true 30 ∧ ¬ Generated false 30 := by
  rw [← mem_gap, ← mem_hit, ← mem_gap, gap_list, hit_list]
  decide
#print axioms PeriodMask.bit
#print axioms PeriodMask.minor
#print axioms PeriodMask.wedge
#print axioms PeriodMask.pf
#print axioms PeriodMask.independent
#print axioms PeriodMask.containsAP
#print axioms PeriodMask.image
#print axioms PeriodMask.pack
#print axioms PeriodMask.labels
#print axioms PeriodMask.sector
#print axioms PeriodMask.mem_pack
#print axioms PeriodMask.mem_image
#print axioms PeriodMask.Generated
#print axioms PeriodMask.gapMask
#print axioms PeriodMask.hitMask
#print axioms PeriodMask.evenMask
#print axioms PeriodMask.oddMask
#print axioms PeriodMask.gap_image
#print axioms PeriodMask.hit_image
#print axioms PeriodMask.even_image
#print axioms PeriodMask.odd_image
#print axioms PeriodMask.gap_iff
#print axioms PeriodMask.hit_iff
#print axioms PeriodMask.even_iff
#print axioms PeriodMask.odd_iff
#print axioms PeriodMask.zero_excluded
#print axioms PeriodMask.disjoint
#print axioms PeriodMask.even_partition
#print axioms PeriodMask.rank_two
#print axioms PeriodMask.all_classes
#print axioms PeriodMask.distinct_labels
#print axioms PeriodMask.counts
#print axioms PeriodMask.hit_list
#print axioms PeriodMask.gap_list
#print axioms PeriodMask.mem_gap
#print axioms PeriodMask.mem_hit
#print axioms PeriodMask.labels_sector
#print axioms PeriodMask.parity_counts
