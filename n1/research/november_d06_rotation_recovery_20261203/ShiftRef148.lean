import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace D06ShiftRef148
/-- Allocating independent buffers for the externally shifted and reciprocal arc,
even when the comb is empty. Integer division is conservatively encoded by 256d≤K. -/
theorem terminal_budget (K M d : ℕ) (hm : 2 ≤ M) (hk : 16*M ≤ K)
    (hd : 256*d ≤ K) : 2*M+4*(1+34*d) ≤ K := by omega

/-- The folded AP expression after extracting its exact shift: no physical
reweighting or assumed palindromic stencil. -/
theorem reverse_damp (t : ℝ) (ht : 0<t) (ht' : t≤1) (k M D : ℕ)
    (hk : 2*M+4*D ≤ k) (g gr u : ℝ) (hu : 0≤u)
    (hf : |g| ≤ u) (hr : |t^(2*D)*gr| ≤ 2*u) :
    t^M*g^2 + t^(k-M)*gr^2 ≤ 5*t^M*u^2 := by
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hk
  have hpow : t^b ≤ 1 := pow_le_one₀ ht.le ht'
  have hrev : k-M = M+2*D+2*D+b := by omega
  have h1 : g^2 ≤ u^2 := by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hu).2 hf
  have h2 : (t^(2*D)*gr)^2 ≤ (2*u)^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity : 0≤2*u)).2 hr
  have h3 : t^(k-M)*gr^2 ≤ t^M * (2*u)^2 := by
    calc
      _ = t^M * ((t^(2*D)*gr)^2 * t^b) := by rw [hrev]; simp only [pow_add]; ring
      _ ≤ t^M * ((t^(2*D)*gr)^2 * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (sq_nonneg _)) (by positivity)
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left h1 (show 0≤t^M by positivity)]

/-- Old high-h invoice is controlled by the genuine oscillator after the cutoff,
not by comparison to an exponentially suppressed shifted witness. -/
theorem high_invoice (h L W arc g : ℝ) (hh : 0<h)
    (hcut : 1≤L*h) (ha : 1/2≤arc) (hg : g≤W^2/h) :
    g ≤ 2*W^2*L^2*arc*h := by
  have hc : 1 ≤ (L*h)^2 := by nlinarith [sq_nonneg (L*h-1)]
  have step : 1 ≤ 2*arc*(L*h)^2 :=
    le_trans hc (by nlinarith [mul_nonneg (show 0≤2*arc-1 by linarith) (sq_nonneg (L*h))])
  apply le_trans hg
  apply (div_le_iff₀ hh).mpr
  nlinarith [mul_le_mul_of_nonneg_left step (sq_nonneg W)]

/-- Tiny-h lower invoice at the last shifted lag, without any positive lower
bound on h or on the physical mass spacing. -/
theorem tiny_invoice (N M h s u rho f t w : ℝ) (hN : 0<N) (hM : 0<M)
    (hh : 0≤h) (hs : N/(32*M)≤s)
    (hu : s*h/2≤u) (hr : 0≤rho) (hf : rho*u ≤ f)
    (ht : rho≤t) (hw : 1/(N*M) ≤ w) :
    rho^3*N*h^2/(4096*M^3) ≤ w*t*f^2 := by
  have hsh : N/(32*M)*h/2 ≤ u :=
    le_trans (by gcongr) hu
  have hp : 0 ≤ rho*(N/(32*M)*h/2) := by positivity
  have hf' : rho*(N/(32*M)*h/2) ≤ f :=
    le_trans (mul_le_mul_of_nonneg_left hsh hr) hf
  have hsquare := (sq_le_sq₀ hp (le_trans hp hf')).2 hf'
  have hw0 : 0≤w := le_trans (by positivity : 0≤1/(N*M)) hw
  have ht0 : 0≤t := le_trans hr ht
  have hwt : 0≤w*t := mul_nonneg hw0 ht0
  calc
    _ = (1/(N*M))*rho*(rho*(N/(32*M)*h/2))^2 := by field_simp; ring
    _ ≤ _ := by gcongr

/-- The price for converting signed multiplier cancellation into an upper bound
on a common positive joint measure: pointwise, with finite dyadic overlap. -/
theorem source_domination {ι : Type*} (I : Finset ι) (w f heat : ι → ℝ)
    (A B D : ℝ) (hA : 0≤A) (hB : 0≤B)
    (hw : ∀ i∈I, 0≤w i ∧ w i≤A) (hf : ∀ i∈I, |f i|≤B)
    (hh : ∀ i∈I, 0≤heat i ∧ heat i≤D) :
    |∑ i∈I, w i*f i*heat i| ≤ I.card*(A*B*D) := by
  calc
    _ ≤ ∑ i∈I, |w i*f i*heat i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i∈I, A*B*D := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul, abs_mul, abs_of_nonneg (hw i hi).1, abs_of_nonneg (hh i hi).1]
      exact mul_le_mul (mul_le_mul (hw i hi).2 (hf i hi) (abs_nonneg _) hA)
        (hh i hi).2 (hh i hi).1 (mul_nonneg hA hB)
    _ = _ := by simp

#print axioms source_domination
#print axioms terminal_budget
#print axioms reverse_damp
#print axioms high_invoice
#print axioms tiny_invoice
end D06ShiftRef148
