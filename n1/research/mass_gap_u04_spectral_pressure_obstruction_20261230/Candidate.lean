import XuGap.WardGramPhysical

/-! Strict row tests and continuous convex interpolation of two admissible rows. -/
noncomputable section
namespace SoftRank
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Matrix Finset
open XuGap.WardGram
variable {I X : Type} [Fintype I] [TopologicalSpace X]
   {M : Matrix I I ℂ} {u b : ℝ} {x y : I → ℂ}

def permitted (M : Matrix I I ℂ) (u : ℝ) (x : I → ℂ) : Prop :=
  len x ≤ 1 ∧ len (x ᵥ* M) ≤ u

def merit (M : Matrix I I ℂ) (u : ℝ) (x : I → ℂ) : ℝ :=
  min (min (len x - 1/2) (1-len x)) (u-len (x ᵥ* M))

theorem candidate (h : 0 < merit M u x) : 1/2 < len x ∧ permitted M u x := by
  rw [merit,lt_min_iff,lt_min_iff] at h
  exact ⟨by linarith [h.1.1],by linarith [h.1.2],by linarith [h.2]⟩

theorem continuous_length : Continuous (len (J:=I)) :=
  (EuclideanSpace.equiv I ℂ).symm.continuous.norm

theorem merit_input (M : Matrix I I ℂ) (u : ℝ) : Continuous (merit M u) :=
  ((continuous_length.sub continuous_const).min
    (continuous_const.sub continuous_length)).min
      (continuous_const.sub (continuous_length.comp (continuous_id.matrix_vecMul continuous_const)))

theorem merit_field (x : I → ℂ) (u : ℝ) : Continuous (fun M => merit M u x) :=
  continuous_const.min
    (continuous_const.sub (continuous_length.comp (continuous_const.matrix_vecMul continuous_id)))

def blend (b : ℝ) (x y : I → ℂ) := (b:ℂ) • x + ((1-b:ℝ):ℂ) • y

theorem convex_length (hb : 0 ≤ b) (he : b ≤ 1) (hx : len x ≤ u) (hy : len y ≤ u) :
    len (blend b x y) ≤ u := by
  have h : ∀ X Y : I → ℂ, len (X+Y) ≤ len X + len Y := by
    intro X Y
    rw [len,map_add]
    exact norm_add_le _ _
  refine (h _ _).trans ?_
  rw [len_smul,len_smul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg hb,abs_of_nonneg (sub_nonneg.mpr he)]
  nlinarith [mul_le_mul_of_nonneg_left hx hb,
    mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr he)]

theorem permit_blend (hb : 0 ≤ b) (he : b ≤ 1)
    (hx : permitted M u x) (hy : permitted M u y) : permitted M u (blend b x y) := by
  refine ⟨convex_length hb he hx.1 hy.1,?_⟩
  rw [blend,Matrix.add_vecMul,Matrix.vecMul_smul,Matrix.vecMul_smul]
  exact convex_length hb he hx.2 hy.2

#print axioms SoftRank.permitted
#print axioms SoftRank.merit
#print axioms SoftRank.candidate
#print axioms SoftRank.continuous_length
#print axioms SoftRank.merit_input
#print axioms SoftRank.merit_field
#print axioms SoftRank.blend
#print axioms SoftRank.convex_length
#print axioms SoftRank.permit_blend

end SoftRank
end
