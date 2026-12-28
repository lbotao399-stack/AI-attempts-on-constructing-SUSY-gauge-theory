import XuGap.KernelCount
import XuGap.ModeSector

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Full-height selections that vanish outside the right nullity
-/

variable (r : XuGap.ActualU1FiniteRegulator)

def radicalLaw (W : Family r) := ∀ U, gaugeDensity r.beta U ≠ 0 → KillsRadical r U (W U)

theorem original_radical : radicalLaw r original := kills_original r
theorem bare_radical : radicalLaw r bareSource := kills_bare r
theorem centered_radical : radicalLaw r centeredSource := kills_centered r

variable {W : Family r} (h : radicalLaw r W) (xs : List (SourceRow r))

include h

theorem count_vanish {m : TupleMark r} {H : ℝ} (b : tupleCap r m H)
    (U : r.gaugeConfig)
    (e : gaugeDensity r.beta U ≠ 0 → ∀ t, zeroEntries t = modeCount r U → m U t = 0) :
    markedMass r W m xs [] U = 0 ∧ markedTuple r W m xs [] U = 0 := by
  have z : markedMass r W m xs [] U = 0 := by
    by_cases d : gaugeDensity r.beta U = 0
    · have k := mass_le r W b xs [] U
      rw [multi_zero r _ _ _ d,mul_zero] at k
      exact le_antisymm k (mass_nonneg r _ _ _ _ _)
    exact tupleMass_count d _ _ (radical_degree r d (h U d)) _
      (fun t ht => e d t (Nat.cast_injective (R := ℂ) ht))
  exact ⟨z,norm_eq_zero.mp (le_antisymm
    ((mass_dominates r W m xs [] U).trans_eq z) (norm_nonneg _))⟩

theorem regular_misses {U : r.gaugeConfig} (p : U ∈ modeSector r 0) :
    markedMass r W (kernelMark r) xs [] U = 0 ∧ markedTuple r W (kernelMark r) xs [] U = 0 := by
  apply count_vanish r h xs (hit_cap r _)
  intro _ t ht
  have a : ¬ hit {0} t := by rw [← zeroEntries_pos,ht,p.2]; exact lt_irrefl _
  simp only [hitMark,if_neg a]

theorem singular_hits {U : r.gaugeConfig} (p : U ∉ modeSector r 0) :
    markedMass r W (1-kernelMark r) xs [] U = 0 ∧
      markedTuple r W (1-kernelMark r) xs [] U = 0 := by
  apply count_vanish r h xs (miss_cap r _)
  intro a t ht
  have g := (zeroEntries_pos t).mp (Nat.pos_of_ne_zero fun k => p ⟨a,ht.symm.trans k⟩)
  simp only [Pi.sub_apply,Pi.one_apply,hitMark,if_pos g,sub_self]

#print axioms XuGap.OriginalMeasure.Occupied.original_radical
#print axioms XuGap.OriginalMeasure.Occupied.bare_radical
#print axioms XuGap.OriginalMeasure.Occupied.centered_radical
#print axioms XuGap.OriginalMeasure.Occupied.count_vanish
#print axioms XuGap.OriginalMeasure.Occupied.regular_misses
#print axioms XuGap.OriginalMeasure.Occupied.singular_hits

end XuGap.OriginalMeasure.Occupied
