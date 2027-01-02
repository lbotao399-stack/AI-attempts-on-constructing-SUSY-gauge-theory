import Su2Joint.SourceCost

/-! Bounded Borel rows, including gauge-dependent ones, define a complete tagged density. Unmarked tags are never assigned a numerical source value. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable {J : Type} [DecidableEq J]

theorem observable_row (f : Config n → Test (Slot n))
    (h : ∀ i, Bounded n (fun U => f U i)) :
    Observable n (Slot n) (fun U => gen (f U)) := by
  have he (U : Config n) : gen (f U) = ∑ i, (f U i) • gen ((1 : Op n) i) := by
    rw [gen_rows,Matrix.vecMul_one]
  simp only [he]
  exact Observable.sum Finset.univ _ (fun i _ => .mulScalar (h i) (.const _))

omit [DecidableEq J] in
theorem observable_embed {P : Config n → Bra (Slot n)} (h : Observable n (Slot n) P) :
    Observable n (Slot n ⊕ J) (fun U => ExteriorAlgebra.map (physicalRows _ _) (P U)) :=
  h.linear (fun _ => (ExteriorAlgebra.map (physicalRows (Slot n) J)).toLinearMap)
    (fun _ => .const _)

variable (F : Config n → J → Test (Slot n))
  (h : ∀ j i, Bounded n (fun U => F U j i))
include h in
theorem observable_generate (L : List J) :
    Observable n (Slot n ⊕ J) (fun U => generate (F U) L) := by
  induction L with
  | nil => exact .const 1
  | cons j L ih =>
    simp only [generate_cons,insertionFactor]
    have hR := observable_embed (J:=J) (observable_row (fun U => F U j) (h j))
    simp only [gen,ExteriorAlgebra.map_apply_ι] at hR
    exact ((Observable.const 1).add ((Observable.const _).product hR)).product ih

variable [Fintype J]
def loadRows (D : Relative n) : Tagged n J :=
  ⟨_, (observable_generate F h Finset.univ.toList).product (observable_embed D.bounded)⟩

theorem loaded_value (D : Relative n) (U : Config n) :
    (loadRows F h D).value U = supplied (F U) Finset.univ.toList (D.value U) := rfl

theorem loaded_order (D : Relative n) (U : Config n) {k : ℕ} (q : Fin k → J) :
    ((loadRows F h D).extract (List.ofFn q)).value U =
      ((-1:ℂ)^(k*(k-1)/2)) • (blade (F U ∘ q) * D.value U) := by
  exact supplied_order (F U) _ (Finset.nodup_toList _) q (by simp) _

theorem loaded_cost (ρ : Weights J) (D : Relative n) (M : J → ℝ)
    (hf : ∀ U j, len (F U j) ≤ M j) :
    (loadRows F h D).cost ρ ≤ Real.exp (2 * ∑ j, ρ.value j * M j) * D.cost := by
  apply uniform_le
  intro U
  rw [loaded_value]
  apply (supplied_cost _ _ _).trans
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) (pointwise _ D.bounded U) (nonnegative _ _)
    (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (hf U j) (ρ.positive j).le) (by norm_num)

end XuGap.Su2Construction.Joint
end
