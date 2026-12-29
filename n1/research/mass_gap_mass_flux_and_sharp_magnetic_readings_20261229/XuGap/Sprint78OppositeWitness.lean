import XuGap.Sprint78ReceiverAngle

/-!
# A witnessing opposite vector for the upper estimate
-/
noncomputable section
namespace XuGap.Sprint78
open scoped InnerProductSpace ComplexConjugate
open Submodule Module XuGap.Sprint26 XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Op Config)
variable {n K : ℕ} {U : Config n} {B ε t : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

theorem opposite_vector {F P : Submodule ℂ E} {y : E} (hy : y ∈ F)
    (lt : ‖pr P y‖ < ‖y‖) :
    ∃ z ∈ Pᗮ, z ≠ 0 ∧ ‖y‖ * ‖pr Fᗮ z‖ ≤ ‖pr P y‖ * ‖z‖ := by
  let z := pr Pᗮ y
  have e : ‖y‖^2 = ‖pr P y‖^2 + ‖z‖^2 := pr_sq P y
  have u : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at e
    nlinarith [norm_nonneg (pr P y)]
  refine ⟨z,pr_mem _ _,u,?_⟩
  have c := norm_inner_le_norm (𝕜:=ℂ) (pr F z) y
  rw [pr_symm,pr_self hy] at c
  rw [show ‖⟪z,y⟫_ℂ‖ = ‖z‖^2 from pr_inner _ _] at c
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow]
  have h := pow_le_pow_left₀ (sq_nonneg _) c 2
  rw [mul_pow] at h
  have f := congrArg (fun k => k * ‖y‖^2) (pr_sq F z)
  have g := congrArg (fun k => k * ‖z‖^2) e
  dsimp only at f g
  linarith only [h,f,g]

theorem receiver_le {P F W : Submodule ℂ E} {b : E} (hb : b ∈ W) (minus : W ≤ Pᗮ) :
    ‖pr (receiver P F W) (pr F b)‖ ≤ ‖pr Fᗮ b‖ := by
  let L := receiver P F W
  have hz : pr L b = 0 := pr_zero.mpr (orthogonal_le (show L ≤ P from inf_le_right) (minus hb))
  have e := pr_contract L (pr Fᗮ b)
  rw [pr_other, map_sub, hz, zero_sub, norm_neg, ← pr_other] at e
  exact e

theorem sharp_witness {P F W : Submodule ℂ E} {b : E}
    (hb : b ∈ W) (h1 : ‖b‖ = 1) (minus : W ≤ Pᗮ)
    (low : ‖pr Fᗮ b‖ ≤ t) (cap : t ≤ 1/1024) :
    ∃ z ∈ Pᗮ, z ≠ 0 ∧ (1-t^2)*‖pr Fᗮ z‖ ≤ ‖pr (receiver P F W) (pr F b)‖ * ‖z‖ := by
  obtain ⟨y,hy,size,e⟩ := cancellation P F hb
  have a : ‖pr P y‖ ≤ t := by rw [e]; exact (receiver_le hb minus).trans low
  have h := pr_sq F b
  rw [h1,one_pow] at h
  have h2 := pow_le_pow_left₀ (norm_nonneg _) low 2
  have c := pr_contract F b
  rw [h1] at c
  have f : 1 - t^2 ≤ ‖y‖ := by
    nlinarith only [h,h2,c,size,mul_le_mul_of_nonneg_left c (norm_nonneg (pr F b))]
  have lt : ‖pr P y‖ < ‖y‖ := by nlinarith [norm_nonneg (pr P y)]
  obtain ⟨z,hz,nz,est⟩ := opposite_vector hy lt
  rw [e] at est
  exact ⟨z,hz,nz,(mul_le_mul_of_nonneg_right f (norm_nonneg _)).trans est⟩

/-- The two singular values of the effective map coincide. Use its
second column in the original neutral basis, in units of 1/n. -/
def effective (M : Op n) : ℝ :=
  (n:ℝ)*‖pr (receiver (physicalPlus n) (occupied M) (trialMinus n))
    (pr (occupied M) (initial n 1))‖

theorem actual_witness [NeZero n] (s : Selection) (g : ready s B n K) (d : Band U B)
    (q : U ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4)) :
    let t := (1+s.D*s.C)*s.ε
    effective d.F ≤ t ∧
    ∃ z ∈ (physicalPlus n)ᗮ, z ≠ 0 ∧ z ∈ (missing d.F)ᗮ ∧
      (1-t^2)*((n:ℝ)*‖bandDirac d.F z‖) ≤ effective d.F * ‖z‖ := by
  obtain ⟨_,_,_,_,lm,_⟩ := original_tests s g d q
  have hn : (1:ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  have h1 : ‖initial n 1‖ = 1 := unit_opposite _
  have h := lm _ (initial_in n 1)
  rw [h1, mul_one] at h
  have low := (le_mul_of_one_le_left (norm_nonneg _) hn).trans h
  obtain ⟨z,hz,nz,a⟩ := sharp_witness (initial_in n 1) h1 (trial_minus n) low s.shift.2.2.2.1
  refine ⟨(mul_le_mul_of_nonneg_left (receiver_le (initial_in n 1) (trial_minus n))
    (Nat.cast_nonneg n)).trans h,z,hz,nz,orthogonal_le (show missing d.F ≤ physicalPlus n from
    inf_le_right) hz,?_⟩
  have act := band_binding (physicalPlus n) (occupied d.F) (onFields d.F)
    (bandDirac d.F) (band_graph d).1 (band_action d.F)
  rw [act, overlap_minus hz, mul_left_comm, effective, mul_assoc (n:ℝ) _ ‖z‖]
  exact mul_le_mul_of_nonneg_left a (Nat.cast_nonneg n)

end XuGap.Sprint78
end

#print axioms XuGap.Sprint78.opposite_vector
#print axioms XuGap.Sprint78.receiver_le
#print axioms XuGap.Sprint78.sharp_witness
#print axioms XuGap.Sprint78.effective
#print axioms XuGap.Sprint78.actual_witness
