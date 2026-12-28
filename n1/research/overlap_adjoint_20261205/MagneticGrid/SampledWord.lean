import WordMoment

/-!
# Counting norm and the physical square normalization on samples
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 advance)
open XuGap.ActualMagneticSignedPaths (Step stepVector axisBlocks)
open XuGap.ActualMagneticPathTransport (displacement)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.NativePTransitions947 (Vec)
open XuGap.MagneticSpin947 (Spin gamma)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin)
open XuGap.ActualNativeBandKernel (KOp)
variable {n : ℕ} [NeZero n] {A : Config n} {V : Site n → Fiber}
    {W : Fin 4 → Site n → Fiber} {C : ℝ}

def word (k : ℕ) (A : Config n) (V : Site n → Fiber) : Fields n :=
  asSite.symm fun x => asSite.symm fun j => wordRow k A V j x

def slash (W : Fin 4 → Site n → Fiber) : Fields n :=
  asSite.symm fun x => asSite.symm fun j => physicalSlash j (fun i => W i x)

def sample (n : ℕ) (v : Vec → Fiber) : Fields n :=
  (n:ℝ)⁻¹^2 • (asSite.symm (v ∘ vertex) : Fields n)

omit [NeZero n] in
theorem from_rows (T : Fields n) {r : ℝ} (h : 0 ≤ r)
    (b : ∀ x j, ‖T x j‖ ≤ r) :
    ‖T‖ ≤ Real.sqrt 3 * (n:ℝ)^2 * r := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2]
  have mt (x : Site n) : ‖T x‖^2 = ∑ j, ‖T x j‖^2 := PiLp.norm_sq_eq_of_L2 _ _
  simp_rw [mt]
  calc
    _ ≤ ∑ _ : Site n, ∑ _ : Fin 3, r^2 :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun j _ =>
        pow_le_pow_left₀ (norm_nonneg _) (b x j) _
    _ = (Real.sqrt 3 * (n:ℝ)^2 * r)^2 := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        show Fintype.card (Site n) = n^4 by simp [Site]; ring]
      rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num)]
      push_cast
      ring

theorem word_total (p : forwardAccurate A V W C) (hc : 0 ≤ C) (k : ℕ) :
    ‖word k A V - (((((n:ℝ)⁻¹:ℝ):ℂ)/2) • slash W)‖ ≤ Real.sqrt 3 * 2*C*secondMoment := by
  have h := (norm_nonneg _).trans (word_estimate p hc k 0 0).2
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  exact (from_rows _ h (fun x j => (word_estimate p hc k j x).2)).trans_eq
    (by field_simp; ring)

theorem rescale_bonds (p : forwardAccurate A V W C) {r : ℝ} (hr : 0 ≤ r) :
    forwardAccurate A (fun x => r • V x) (fun i x => r • W i x) (r*C) := by
  intro x j
  constructor
  · rw [act_real,←smul_sub,smul_comm (n:ℝ)⁻¹,←smul_sub,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg hr,mul_assoc]
    exact mul_le_mul_of_nonneg_left (p x j).1 hr
  · intro i
    rw [act_real,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((p x j).2 i) hr

def harmonic (ε : ℝ) (v : Vec → Fiber) : Prop :=
  ∀ x j, physicalSlash j (fun i => covariant ε v i x) = 0

theorem sampled_trial (ε : ℝ) {v : Vec → Fiber} (h : ContDiff ℝ 2 v)
    (p : periodicColor v) (d : harmonic ε v) :
    ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ) [NeZero n], ∀ k,
      ‖word k (seam (reference ε n)) (asSite (sample n v))‖ ≤ B*(n:ℝ)⁻¹^2 := by
  obtain ⟨C,hC,q⟩ := sampled_forward ε h p
  let b := Real.sqrt 3 * 2*C*secondMoment
  refine ⟨|b|+1,by positivity,?_⟩
  intro n _ k
  have a := rescale_bonds (q n) (sq_nonneg (n:ℝ)⁻¹)
  have z : slash (fun i x => (n:ℝ)⁻¹^2 • covariant ε v i (vertex (n:=n) x)) = 0 := by
    apply PiLp.ext
    intro x
    apply PiLp.ext
    intro j
    change physicalSlash j (fun i => (n:ℝ)⁻¹^2 • covariant ε v i (vertex x)) = 0
    simp only [physicalSlash,PiLp.smul_apply,←Complex.coe_smul,map_smul,Matrix.mulVec_smul,
      ←Finset.smul_sum]
    rw [show (∑ i, (asSite.symm (Matrix.mulVec (gammaSpin i)
      (asSite (covariant ε v i (vertex x) j))) : Spin)) = 0 from d _ _, smul_zero]
  have t := word_total a (by positivity) k
  simp only [Function.comp_apply,z,smul_zero,sub_zero] at t
  refine t.trans ?_
  have hb : b ≤ |b|+1 := by linarith [le_abs_self b]
  exact (show Real.sqrt 3 * 2 * ((n:ℝ)⁻¹^2*C) * secondMoment = b*(n:ℝ)⁻¹^2 by
    unfold b; ring).trans_le (mul_le_mul_of_nonneg_right hb (sq_nonneg _))

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.from_rows
#print axioms XuGap.MagneticGrid.word_total
#print axioms XuGap.MagneticGrid.rescale_bonds
#print axioms XuGap.MagneticGrid.sampled_trial
