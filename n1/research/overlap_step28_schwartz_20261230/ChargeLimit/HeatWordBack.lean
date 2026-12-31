import ChargeLimit.HeatWordVectors
import ChargeLimit.VacuumBounds
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-! At fixed regulator the algebraic reverse word gives the operator
adjoint on the nose. Boundedness on the full fixed space follows from
pointwise convergence on that space and the uniform boundedness principle. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat
open Ordered Tubes
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open Physical GNS
variable {K : Flow E} {A : Rows K} {r : ℝ}

namespace Rows
variable (A : Rows K) (V : UnitEnd K)

def finite (n : ℕ) := Finsupp.linearCombination ℂ fun w => A.run (uniform n) w V.vec

omit [CompleteSpace E] in
@[simp] lemma finite_ket (n : ℕ) (w : Word) :
    A.finite V n (ket w) = A.run (uniform n) w V.vec := by
  simp [finite,ket]

omit [CompleteSpace E] in
lemma finite_prepend (n : ℕ) (l : Paper.Field) (f : Test) (P : Formal) :
    A.finite V n (prepend l f P) = (A l).regular (node n) f (A.finite V n P) := by
  induction P using atom_induction with
  | hz => simp
  | ha _ _ h k => rw [map_add,map_add,h,k,map_add,map_add]
  | hs z w =>
    rw [map_smul,map_smul,prepend_ket,finite_ket,map_smul,finite_ket,map_smul]
    rfl

def onFixed (w : Word) (n : ℕ) : K.fixed →L[ℂ] E :=
  (A.run (uniform n) w).comp K.fixed.subtypeL

end Rows

namespace Reflected
variable (ha : Reflected A) (V : UnitEnd K)
include ha

lemma finite_limit (P : Formal) :
    Tendsto (fun n => A.finite V n P) atTop (𝓝 (A.prepare V P)) := by
  induction P using atom_induction with
  | hz => simp only [map_zero]; exact tendsto_const_nhds
  | ha _ _ h k => simp only [map_add]; exact h.add k
  | hs z w =>
    simp only [map_smul,Rows.finite_ket,Rows.prepare_ket]
    exact (ha.vector_limit V shrinks_uniform w).const_smul z

lemma finite_reverse (n : ℕ) (l : Paper.Field) (f : Test) (P : Formal) :
    A.finite V n (reverseField l f P) = star ((A l).regular (node n) f) (A.finite V n P) := by
  simp only [reverseField,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,
    Rows.finite_prepend,ha.regular (scale_node n),sum_apply,smul_apply]

theorem finite_back (n : ℕ) (w : Word) (P : Formal) :
    A.finite V n (GNS.back w P) = star (A.run (uniform n) w) (A.finite V n P) := by
  induction w generalizing P with
  | nil => rw [GNS.back,Rows.run,star_one]; rfl
  | cons e w ih =>
    rcases e with ⟨l,f⟩
    rw [GNS.back,Module.End.mul_apply,ih,ha.finite_reverse,Rows.run,star_mul]
    rfl

lemma fixed_limit (w : Word) (x : K.fixed) :
    ∃ v : E, Tendsto (fun n => A.onFixed w n x) atTop (𝓝 v) := by
  by_cases hx : (x:E) = 0
  · refine ⟨0,?_⟩
    change Tendsto (fun n => A.run (uniform n) w (x:E)) atTop _
    simp only [hx,map_zero]
    exact tendsto_const_nhds
  have hn := norm_pos_iff.mpr hx
  have hc : (‖(x:E)‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  let W : UnitEnd K := ⟨(‖(x:E)‖ : ℂ)⁻¹ • (x:E),K.fixed.smul_mem _ x.property,by
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hn.le,inv_mul_cancel₀ hn.ne']⟩
  refine ⟨_,((ha.vector_limit W shrinks_uniform w).const_smul (‖(x:E)‖ : ℂ)).congr' ?_⟩
  refine Eventually.of_forall fun n => ?_
  change (‖(x:E)‖ : ℂ) • A.run (uniform n) w W.vec = A.run (uniform n) w (x:E)
  rw [← map_smul]
  exact congrArg (A.run (uniform n) w) (smul_inv_smul₀ hc _)

theorem bounded_fixed (w : Word) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∀ x ∈ K.fixed, ‖A.run (uniform n) w x‖ ≤ C * ‖x‖ := by
  have hb : ∃ C : ℝ, ∀ n, ‖A.onFixed w n‖ ≤ C := by
    apply banach_steinhaus
    intro x
    obtain ⟨_,ht⟩ := ha.fixed_limit w x
    obtain ⟨C,hC⟩ := (Metric.isBounded_range_of_tendsto _ ht).exists_norm_le
    exact ⟨C,fun n => hC _ (Set.mem_range_self n)⟩
  obtain ⟨C,hC⟩ := hb
  exact ⟨C,(norm_nonneg (A.onFixed w 0)).trans (hC 0),fun n x hx =>
    ((A.onFixed w n).le_opNorm ⟨x,hx⟩).trans (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg x))⟩

theorem fixed_row (w : Word) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Formal, ∀ x ∈ K.fixed,
      ‖⟪A.prepare V (GNS.back w P),x⟫_ℂ‖ ≤ (C * ‖A.prepare V P‖) * ‖x‖ := by
  obtain ⟨C,hC,hb⟩ := ha.bounded_fixed w
  refine ⟨C,hC,fun P x hx => ?_⟩
  refine le_of_tendsto_of_tendsto
    ((ha.finite_limit V (GNS.back w P)).inner (𝕜:=ℂ) (tendsto_const_nhds (x:=x))).norm
    (((ha.finite_limit V P).norm.const_mul C).mul_const ‖x‖) ?_
  filter_upwards with n
  rw [ha.finite_back V,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
  exact (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (hb n x hx)
    (norm_nonneg _)).trans_eq (by ring))

end Reflected
end ChargeLimit.Heat
