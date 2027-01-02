import TargetLocalNoise.Envelope

/-! Leibniz with a complex density. No centering, factorization, or extra smallness of its differentiated slots is needed. -/

namespace TargetLocalNoise
noncomputable section
open Filter Topology
variable {E X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
def Density (Q : E → ℂ) (B d : ℝ) : Prop :=
  ∀ z, ‖z‖ ≤ 1 → ContDiffAt ℝ 6 Q z ∧
    ∀ i : ℕ, i ≤ 6 → ‖iteratedFDeriv ℝ i Q z‖ ≤ B * (1+d)^i

theorem binomial (k : ℕ) (K : ℝ) :
    ∑ i ∈ Finset.range (k+1), (k.choose i : ℝ) * 2^i * K = 3^k * K := by
  rw [← Finset.sum_mul,show (3:ℝ) = 2+1 from by norm_num,add_pow]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [one_pow,mul_one,mul_comm]

theorem density_at {F : X → ℂ} {A : E → X} {Q : E → ℂ} {M r d s B : ℝ}
    {z : E} (hz : ‖z‖ ≤ 1) (hf : Outer F (A z) M) (ha : Inner A z r d)
    (hd : 0 ≤ d) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hq : Density Q B d) (hb : 0 ≤ B)
    (hg : ∀ j : ℕ, j ≤ 6 → ‖iteratedFDeriv ℝ j (F ∘ A) z‖ ≤ budget M r s d)
    {k : ℕ} (hk : k ≤ 6) :
    ‖iteratedFDeriv ℝ k (fun x => Q x * F (A x)) z‖ ≤ 3^k * (B * budget M r s d) := by
  refine (weighted (hq z hz).1 (hf.1.comp z ha.1) hk).trans ?_
  rw [← binomial]
  refine Finset.sum_le_sum fun i hi => ?_
  have hki := Finset.mem_range_succ_iff.mp hi
  have hp := hki.trans hk
  have e := envelope_at hf ha hd hr hr' (i:=i) (j:=k-i) (by omega) (hg _ (by omega))
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((hq z hz).2 i hp) (Nat.cast_nonneg (k.choose i)))
    (norm_nonneg _)).trans ?_
  rw [mul_assoc, mul_assoc]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e hb)
    (Nat.cast_nonneg (k.choose i))).trans_eq ?_
  ring

theorem density_bound {F : X → ℂ} {A : E → X} {Q : E → ℂ} {M r d s B : ℝ}
    (h : Sample F A M r d) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hq : Density Q B d) (hb : 0 ≤ B)
    (h0 : F 0 = 0) (h1 : fderiv ℝ F 0 = 0)
    (h2 : ‖iteratedFDeriv ℝ 2 (F ∘ fderiv ℝ A 0) 0‖ ≤ M * (s+d)^2)
    {k : ℕ} (hk : k ≤ 6) (z : E) (hz : ‖z‖ ≤ 1) :
    ‖iteratedFDeriv ℝ k (fun x => Q x * F (A x)) z‖ ≤ 3^k * (B * budget M r s d) := by
  exact density_at hz (h.outer z hz) (h.inner z hz) ((norm_nonneg _).trans h.start)
    hr hr' hq hb (fun _ hj => sample_bound h hr hr' h0 h1 h2 hj z hz) hk

end
end TargetLocalNoise

#print axioms TargetLocalNoise.Density
#print axioms TargetLocalNoise.binomial
#print axioms TargetLocalNoise.density_at
#print axioms TargetLocalNoise.density_bound
