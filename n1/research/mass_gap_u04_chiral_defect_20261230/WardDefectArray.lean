import XuGap.WardDefectLimited
import XuGap.WardDefectReference
import XuGap.WardDefectSelection

/-!
# An arbitrary restricted order between k+d and the full determinant

The input d may be a lower bound on the signed discrepancy. It need
not be the full defect, or vary with the links.
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.WardGram XuGap.ActualFilledCenteredNative948
namespace XuGap.WardDefect

variable {n k : ℕ} [NeZero n] (β : ℝ) (U : Config n) (m : ℝ)
    (f : Fin k → NativeRow n) (p q : ℕ) {b : ℝ}

theorem array (e : Even n) (hu : gaugeDensity β U ≠ 0) (hm : 0 ≤ m) (hm₁ : m ≤ 1)
    (hp : 0 < p) (hb : 0 < b) (hmb : m ≤ b) {d : ℕ} (hd : d ≤ defect U m f)
    (hq : k+d ≤ q) :
    ‖LatticeGap.berezin U m (centered (List.ofFn f))‖ ≤
      Real.sqrt (m^d * price m f / b^(k+d)) * reference (kernel U m) p q b := by
  obtain ⟨u,hc,_,_,hz⟩ := limited β U m f e hu hm hd hm₁ hb hmb
  have hr := witness (kernel U m) p q b hp u (hc.le.trans ((min_le_left _ _).trans hq))
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (reference_nn _ _ _ _))
  have hn := mul_nonneg (pow_nonneg hm d) (price_nonneg m f)
  rw [mul_pow,Real.sq_sqrt (div_nonneg hn (pow_nonneg hb.le _)),
    div_mul_eq_mul_div,le_div_iff₀ (pow_pos hb _),mul_comm]
  exact hz.trans (mul_le_mul_of_nonneg_left hr hn)

theorem charged_array (r : XuGap.ActualU1FiniteRegulator) (V : r.gaugeConfig)
    (s : Fin k → ℤ) (g : Fin k → r.slots → ℂ)
    (hu : gaugeDensity r.beta V ≠ 0) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hf : ∀ i, g i ᵥ* chir = (s i:ℂ) • g i)
    (hm : 0 ≤ m) (hm₁ : m ≤ 1) (hp : 0 < p) (hb : 0 < b) (hmb : m ≤ b)
    {d : ℕ} (hd : d ≤ mismatch r V s) (hq : k+d ≤ q) :
    ‖LatticeGap.berezin V m (centered (List.ofFn g))‖ ≤
      Real.sqrt (m^d * price m g / b^(k+d)) * reference (kernel V m) p q b :=
  array r.beta V m g p q r.geometry.even hu hm hm₁ hp hb hmb
    (hd.trans (count_mismatch r V m s g hu hs hf)) hq

#print axioms XuGap.WardDefect.array
#print axioms XuGap.WardDefect.charged_array

end XuGap.WardDefect
