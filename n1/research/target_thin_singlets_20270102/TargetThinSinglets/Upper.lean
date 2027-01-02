import TargetThinSinglets.Growth

/-! A one-sided hypothesis for the measured real part. Negative values and imaginary parts have no cost in this hypothesis. -/

namespace TargetThinSinglets
noncomputable section
open Finset Filter MeasureTheory Paper TargetMassCoefficients
open TargetCenteredSusceptibility DoubledMassTarget DoubledMassNativePhase
open DoubledMassNativeJets DoubledMassNativeIntegrability DoubledMassNativeReparam
open TargetBilinearContacts TargetThinOrders TargetThinPolynomials TargetReconstruction
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : Matrix Paper.Field Paper.Field ℂ}
variable {z : ℕ → ℝ} {f g : ℕ → ℂ} {B : ℕ → ℝ}
def upper (z : ℕ → ℝ) (f : ℕ → ℂ) : Prop :=
  ∃ b : ℕ → ℝ, slow z b ∧ ∀ᶠ n in atTop, (f n).re ≤ b n

theorem upper_of (h : slow z f) : upper z f :=
  ⟨_, h.norm, Eventually.of_forall fun n => Complex.re_le_norm (f n)⟩

theorem upper.mono (h : upper z g) (b : ∀ᶠ n in atTop, (f n).re ≤ (g n).re) :
    upper z f := by
  obtain ⟨v,hv,he⟩ := h
  exact ⟨v,hv,b.and he |>.mono fun _ p => p.1.trans p.2⟩

theorem upper.sub (h : upper z g) (hz : Tendsto z atTop atTop) (a : slow z f) :
    upper z (fun n => g n - f n) := by
  obtain ⟨v,hv,he⟩ := h
  refine ⟨_,hv.add a.norm hz,?_⟩
  filter_upwards [he] with n hn
  rw [Complex.sub_re]
  rw [sub_eq_add_neg]
  exact add_le_add hn (by simpa using Complex.re_le_norm (-(f n)))

theorem upper.add (h : upper z f) (h' : upper z g) (hz : Tendsto z atTop atTop) :
    upper z (fun n => f n + g n) := by
  obtain ⟨v,hv,he⟩ := h
  obtain ⟨u,hu,hd⟩ := h'
  refine ⟨_,hv.add hu hz,?_⟩
  filter_upwards [he,hd] with n hn hp
  exact add_le_add hn hp

theorem upper.mul (h : upper z f) (hs : slow z B) (hb : ∀ n, 0 ≤ B n) :
    upper z (fun n => (B n : ℂ) * f n) := by
  obtain ⟨v,hv,he⟩ := h
  refine ⟨_,hs.mul hv,?_⟩
  filter_upwards [he] with n hn
  simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using
    (mul_le_mul_of_nonneg_left hn (hb n))

theorem upper.sum (hz : Tendsto z atTop atTop) (a : ℕ → ℕ → ℂ) (j : ℕ)
    (h : ∀ i ≤ j, upper z (a i)) : upper z (fun n => ∑ i ∈ range (j+1), a i n) := by
  induction j with
  | zero => simpa using h 0 le_rfl
  | succ j ih =>
    simp_rw [sum_range_succ _ (j+1)]
    exact (ih fun i hi => h i (by omega)).add (h _ le_rfl) hz

end
end TargetThinSinglets

#print axioms TargetThinSinglets.upper
#print axioms TargetThinSinglets.upper_of
#print axioms TargetThinSinglets.upper.mono
#print axioms TargetThinSinglets.upper.sub
#print axioms TargetThinSinglets.upper.add
#print axioms TargetThinSinglets.upper.mul
#print axioms TargetThinSinglets.upper.sum
