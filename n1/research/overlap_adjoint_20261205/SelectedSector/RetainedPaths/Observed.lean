import RetainedPaths.CompleteCost
import SignedRows.MeasuredClasses

/-! Each retained path label gives a measurable table on the original chart. The indicator of a sending choice is independent of that field. -/
namespace XuGap.RetainedPaths
noncomputable section
open scoped BigOperators
open SignedRows
open GroupedPaths
variable {Ω Y : Type} {n : ℕ} {α : ℝ}
    (A : Paths Ω α (Fin n) Y) (C : Paths Ω α (Fin n) (Fin n)) (k : ℕ)

open ActualWickTablePolynomial851
variable [Fintype Y] [LinearOrder Y] [MeasurableSpace Ω]

theorem observed (ha : 0 ≤ α) (o : pathMeasurable A) (p : pathMeasurable C)
    (τ : ∀ i, label A C k i) (h : ℝ) (y : Finset Y) :
    Measurable (fun x => scaled A C k h τ x y) := by
  have op : Measurable (fun x => pickOpen (openRead A C k x) τ) := by
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
    unfold pickOpen
    rcases τ i with r|(l|q)
    · exact measured_layer (A.get i j) ha (o i j) _
    · simp only [openRead, Sum.elim_inr, Sum.elim_inl]
      split
      · exact o i _ _
      · exact measurable_const
    · exact measurable_const
  have pr : Measurable (fun x => pickPair (pairRead A C k x) τ) := by
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
    unfold pickPair
    rcases τ i with r|(l|q)
    · simp only [pairRead, Sum.elim_inl]
      split
      · exact measured_layer (C.get i j) ha (p i j) _
      · exact measurable_const
    · exact measurable_const
    · simp only [pairRead, Sum.elim_inr]
      split
      · exact p i _ _
      · exact measurable_const
  have r := actualTableReadContinuous (T := (Fin n → Y → ℂ) × (Fin n → Fin n → ℂ))
    (fun _ : Fin n => (Finset.univ : Finset Y).toList) Prod.fst Prod.snd (List.finRange n) y
    (fun i j => (continuous_apply j).comp ((continuous_apply i).comp continuous_fst))
    (fun i j => (continuous_apply j).comp ((continuous_apply i).comp continuous_snd))
  exact ((r.measurable.comp (op.prodMk pr)).const_mul _).div_const _

end
end XuGap.RetainedPaths
#print axioms XuGap.RetainedPaths.observed
