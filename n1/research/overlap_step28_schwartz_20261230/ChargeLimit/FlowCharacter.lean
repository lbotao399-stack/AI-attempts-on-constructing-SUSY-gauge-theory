import ChargeLimit.HeatFixed
import ChargeLimit.ConeIff
import ChargeLimit.FixedSpace

/-! The translation algebra also has characters which annihilate
all smears. Only the remaining characters read a finite momentum.
The half-space tests force each such momentum into the future cone. -/
noncomputable section
open Paper Filter MeasureTheory Set Complex WeakDual
open scoped Topology InnerProductSpace SchwartzMap FourierTransform ContDiff
namespace ChargeLimit.Heat
open Spectral
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {R : Rep E} {φ : R.Character} {p : Fin 4 → ℝ} {z : Four}

def cone (p : Fin 4 → ℝ) : Prop := 0 ≤ p 3 ∧ 0 ≤ lorentzForm p p

def Forward (R : Rep E) := R.Supported cone

lemma Forward.of_core {D : Submodule ℂ E} (C : R.Core D) (h : ∀ u, C.Nonnegative (spin u)) :
    Forward R := C.cone_iff.mpr h

def Live (φ : R.Character) : Prop :=
  ∃ p : Fin 4 → ℝ, R.Wave φ p ∧ ∃ g : Test, HasCompactSupport (⇑g) ∧ φ (R.A g) ≠ 0

lemma live_of_smear {f : Test} (hn : φ (R.A f) ≠ 0) : Live φ := by
  obtain ⟨g,hg,h⟩ := R.detect hn
  obtain ⟨p,hp,_⟩ := R.wave φ hg h
  exact ⟨p,hp,g,hg,h⟩

lemma Live.wave (h : Live φ) : R.Wave φ h.choose := h.choose_spec.1

lemma Live.allowed (h : Live φ) (hr : Forward R) : cone h.choose := by
  obtain ⟨g,hg,hn⟩ := h.choose_spec.2
  apply (Spectral.cone_iff _).mpr
  intro u
  exact R.character_half (spin u) (fun f hf => hr f fun q hq =>
    hf q ((Spectral.cone_iff q).mp hq u)) h.wave hg hn

open Classical in
def signal (R : Rep E) (w : X → ℂ) (φ : R.Character) :=
  if h : Live φ then w (freq h.choose) else 0

lemma Live.signal_eq (h : Live φ) (w : X → ℂ) :
    signal R w φ = w (freq h.choose) := by rw [signal,dif_pos h]

lemma silent (h : ¬Live φ) (w : X → ℂ) : signal R w φ = 0 := by rw [signal,dif_neg h]

theorem smear_signal (R : Rep E) (f : Test) (φ : R.Character) :
    φ (R.A (𝓕 f)) = signal R f φ := by
  by_cases h : Live φ
  · obtain ⟨g,hg,hn⟩ := h.choose_spec.2
    rw [h.signal_eq,R.symbol h.wave hg hn,fourier_phase]
  rw [silent h]
  exact Classical.byContradiction fun hn => h (live_of_smear hn)

lemma same_characters {b c : R.algebra} (h : ∀ φ : R.Character, φ b = φ c) : b = c := by
  apply sub_eq_zero.mp
  exact R.characters_separate fun φ => by rw [map_sub,h,sub_self]

lemma character_norm {b : R.algebra} {M : ℝ} (hm : 0 ≤ M) (h : ∀ φ : R.Character, ‖φ b‖ ≤ M) :
    ‖b‖ ≤ M := by
  rw [← (gelfandTransform_isometry R.algebra).norm_map_of_map_zero
    (map_zero (gelfandTransform ℂ R.algebra)) b]
  exact (ContinuousMap.norm_le _ hm).mpr h

end ChargeLimit.Heat
