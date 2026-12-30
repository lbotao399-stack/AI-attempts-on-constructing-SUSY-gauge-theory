import SignedRows.KeyLayers
import GroupedPaths.MeasuredTable

/-! A summable universal price has countable support. The ambient path type need not be countable. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths ActualWickTablePolynomial851
variable {Ω K Y : Type} {α : ℝ} [MeasurableSpace Ω]

def pathMeasurable (A : Paths Ω α K Y) : Prop :=
  ∀ i j (p : (A.get i j).Path), Measurable (fun x => (A.get i j).value x p)

theorem measured_layer (A : Entry Ω α) (ha : 0 ≤ α)
    (m : ∀ p, Measurable (fun x => A.value x p)) (k : ℕ) :
    Measurable (fun x => layer A x k) := by
  let s := (lengthClass A) ⁻¹' {k}
  let f : ↥s → ℝ := fun p => A.weight p.val
  have sm : Summable f := A.finite.subtype s
  letI : Countable ↥(Function.support f) := sm.countable_support.to_subtype
  have e (x : Ω) : (∑' p : ↥(Function.support f), A.value x p.val.val) = layer A x k := by
    refine tsum_subtype_eq_of_support_subset (f := fun p : ↥s => A.value x p.val) ?_
    intro p hp
    exact ne_of_gt ((norm_pos_iff.mpr hp).trans_le (A.weighted ha x p.val))
  simp_rw [← e]
  exact Measurable.tsum (fun p => m p.val.val)

variable {n : ℕ} [Fintype Y] [LinearOrder Y]
  (A : Paths Ω α (Fin n) Y) (C : Paths Ω α (Fin n) (Fin n))

theorem measured_table (ha : 0 ≤ α) (ma : pathMeasurable A) (mc : pathMeasurable C)
    (τ : Fin n → ℕ) (y : Finset Y) : Measurable (fun x => layerTable A C x τ y) := by
  have r := actualTableReadContinuous (T := (Fin n → Y → ℂ) × (Fin n → Fin n → ℂ))
    (fun _ : Fin n => (Finset.univ : Finset Y).toList) Prod.fst Prod.snd (List.finRange n) y
    (fun i j => (continuous_apply j).comp ((continuous_apply i).comp continuous_fst))
    (fun i j => (continuous_apply j).comp ((continuous_apply i).comp continuous_snd))
  have u : Measurable (fun x => openClass (layerOpen A x) τ) :=
    measurable_pi_iff.mpr (fun i => measurable_pi_iff.mpr (fun j =>
      measured_layer (A.get i j) ha (ma i j) _))
  have v : Measurable (fun x => pairClass (layerPair C x) τ) := by
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
    by_cases e : τ i = τ j
    · simp only [pairClass, if_pos e]
      exact measured_layer (C.get i j) ha (mc i j) _
    simp only [pairClass, if_neg e]
    exact measurable_const
  have m := r.measurable.comp (u.prodMk v)
  simp only [Function.comp_def] at m
  unfold layerTable
  exact m

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.pathMeasurable
#print axioms XuGap.SignedRows.measured_layer
#print axioms XuGap.SignedRows.measured_table
