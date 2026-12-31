import ChargeLimit.HeatFixedLine
import ChargeLimit.HeatWordBack

/-! Projection on the ambient fixed space from the closure of the
specified compact differences. No completeness of the set of
generators in the ambient Hilbert space is assumed. -/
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

def moved : Submodule ℂ E := ((compactSums ⊓ differences).map (A.prepare V)).topologicalClosure

omit [CompleteSpace E] in
lemma moved_closed : IsClosed (A.moved V : Set E) := Submodule.isClosed_topologicalClosure _

instance : CompleteSpace (A.moved V) := (A.moved_closed V).completeSpace_coe

omit [CompleteSpace E] in
lemma moved_cyclic : A.moved V ≤ A.cyclic V := by
  refine Submodule.topologicalClosure_minimal _ ?_ (A.cyclic_closed V)
  rintro _ ⟨P,hP,rfl⟩
  exact A.compact_mem V hP.1

omit [CompleteSpace E] in
lemma moved_sub (a : X) {w : Word} (hw : CompactWord w) :
    A.vector V (shiftWord a w) - A.vector V w ∈ A.moved V := by
  have hp := compact_ket hw
  refine Submodule.le_topologicalClosure _ ⟨motion a 1 (ket w) - ket w,
    ⟨compactSums.sub_mem (compact_motion _ _ hp) hp,Submodule.subset_span ⟨a,ket w,rfl⟩⟩,?_⟩
  rw [map_sub,motion_shift,prepare_ket,prepare_ket]

end Rows

namespace Reflected
variable (ha : Reflected A) (V : UnitEnd K) {x : E}
include ha

lemma fixed_shift (hx : x ∈ K.fixed) (a : X) (w : Word) :
    ⟪x,A.vector V (shiftWord a w)⟫_ℂ = ⟪x,A.vector V w⟫_ℂ := by
  have he := congrArg (inner ℂ x) (ha.translation V w one_pos a)
  rw [Flow.move,← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.star_eq_adjoint,
    K.constant_star hx _ (front_mem one_pos a),← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.star_eq_adjoint,K.constant_star hx _ (tick_future one_pos)] at he
  exact he.symm

lemma fixed_motion (hx : x ∈ K.fixed) (a : X) (P : Formal) :
    ⟪x,A.prepare V (motion a 1 P)⟫_ℂ = ⟪x,A.prepare V P⟫_ℂ := by
  induction P using atom_induction with
  | hz => simp
  | ha _ _ h k => simp only [map_add,inner_add_right,h,k]
  | hs z w =>
    simp only [map_smul,motion_shift,Rows.prepare_ket,inner_smul_right,ha.fixed_shift V hx]

lemma differences_orthogonal {P : Formal} (hP : P ∈ differences) :
    A.prepare V P ∈ K.fixedᗮ := by
  rw [Submodule.mem_orthogonal]
  intro y hy
  induction hP using Submodule.span_induction with
  | mem d hd =>
    obtain ⟨a,u,rfl⟩ := hd
    rw [map_sub,inner_sub_right,ha.fixed_motion V hy,sub_self]
  | zero => simp
  | add _ _ _ _ h k => rw [map_add,inner_add_right,h,k,zero_add]
  | smul _ _ _ h => rw [map_smul,inner_smul_right,h,mul_zero]

lemma moved_orthogonal : A.moved V ≤ K.fixedᗮ := by
  refine Submodule.topologicalClosure_minimal _ ?_ K.fixed.isClosed_orthogonal
  rintro _ ⟨P,hP,rfl⟩
  exact ha.differences_orthogonal V hP.2

theorem fixed_of_orthogonal (hx : x ∈ A.cyclic V) (ho : x ∈ (A.moved V)ᗮ) :
    x ∈ K.fixed := by
  have he (w : Word) (hw : CompactWord w) :
      ⟪x,K.act (tick 1) (A.vector V w)⟫_ℂ = ⟪x,A.vector V w⟫_ℂ := by
    apply ha.heat_pair V hx
    intro a
    exact sub_eq_zero.mp ((inner_sub_right _ _ _).symm.trans
      ((Submodule.mem_orthogonal' _ _).mp ho _ (A.moved_sub V a hw)))
  let S := {v : E | ⟪x,K.act (tick 1) v⟫_ℂ = ⟪x,v⟫_ℂ}
  have hs : IsClosed S := isClosed_eq
    ((innerSL ℂ x).continuous.comp (K.act (tick 1)).continuous) (innerSL ℂ x).continuous
  have hc : (A.cyclic V : Set E) ⊆ S := by
    refine closure_minimal ?_ hs
    rintro _ ⟨P,hP,rfl⟩
    change ⟪x,K.act (tick 1) (A.prepare V P)⟫_ℂ = ⟪x,A.prepare V P⟫_ℂ
    induction hP using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨w,hw,rfl⟩ := h
      rw [Rows.prepare_ket,he w hw]
    | zero => simp
    | add _ _ _ _ h k => simp only [map_add,inner_add_right,h,k]
    | smul _ _ _ h => simp only [map_smul,inner_smul_right,h]
  have h : ⟪x,K.act (tick 1) x⟫_ℂ = ⟪x,x⟫_ℂ := hc hx
  rw [← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.star_eq_adjoint,
    ha.tick_star one_pos] at h
  exact Flow.fixed_iff.mpr (fixed_of_pair (K.contract _ (tick_future one_pos)) h)

theorem projection (hx : x ∈ A.cyclic V) :
    K.fixed.starProjection x = x - (A.moved V).starProjection x := by
  have hm := (A.moved V).starProjection_apply_mem x
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact ha.fixed_of_orthogonal V ((A.cyclic V).sub_mem hx (A.moved_cyclic V hm))
      ((A.moved V).sub_starProjection_mem_orthogonal x)
  intro v hv
  rw [sub_sub_cancel]
  exact (Submodule.mem_orthogonal' _ _).mp (ha.moved_orthogonal V hm) v hv

end Reflected
end ChargeLimit.Heat
