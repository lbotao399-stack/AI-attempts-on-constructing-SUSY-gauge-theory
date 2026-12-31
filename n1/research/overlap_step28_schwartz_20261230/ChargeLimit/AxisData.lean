import ChargeLimit.ResidualSlope
import ChargeLimit.WordSlope

/-! A first-order test with just four coordinate derivatives.
The real vector uses the contravariant convention of the target. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D E : Type} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t : ℝ}
open Complex
open Spectral

structure Axes (G : Entries D) (S : ℝ → Three → D → D) (t : ℝ) (x : D)
    (p : Fin 4 → ℝ) : Prop where
  time : HasDerivAt (heatEntry G S x) (-p 3) t
  space : ∀ i : Fin 3, HasDerivAt (orbitEntry G S t (spatialAxis i) x x)
    (I * ((-p i.castSucc : ℝ) : ℂ)) 0

def PauliTest (G : Entries D) (S : ℝ → Three → D → D) : Prop :=
  ∀ t, 0 < t → ∀ x, ∃ p, Axes G S t x p ∧ ∀ u, Rep.Half (spin u) p

lemma scale_variation {x : D} {a : Three} {p : ℝ}
    (h : HasDerivAt (orbitEntry G S t a x x) (I * p) 0) (s : ℝ) :
    HasDerivAt (orbitEntry G S t (s • a) x x) (I * ((p*s : ℝ) : ℂ)) 0 := by
  have he : HasDerivAt (orbitEntry G S t a x x) (I * p) ((0:ℝ)*s) := by simpa
  have hd := he.scomp 0 ((hasDerivAt_id' (0:ℝ)).mul_const s)
  have hh : orbitEntry G S t (s • a) x x =
      orbitEntry G S t a x x ∘ (fun r : ℝ => r*s) := by
    funext r
    simp only [orbitEntry,Function.comp_apply,smul_smul]
  rw [hh,ofReal_mul,← mul_assoc,mul_comm _ (s:ℂ),← real_smul]
  simpa only [one_mul] using hd

namespace Axes
variable {x : D} {p q : Fin 4 → ℝ} (h : Axes G S t x p)
include h

lemma energy : dissipation G S t x = p 3 := by
  rw [dissipation,h.time.deriv,neg_neg]

theorem unique (b : Axes G S t x q) : p = q := by
  funext i
  cases i using Fin.lastCases with
  | last => exact h.energy.symm.trans b.energy
  | cast i =>
    have he := (h.space i).unique (b.space i)
    exact neg_injective (ofReal_injective (mul_left_cancel₀ I_ne_zero he))

theorem direction (w : ShiftLaw G S) (hg : Gram G) (ht : 0 < t) (a : Three) :
    HasDerivAt (orbitEntry G S t a x x) (I * spacePair p a) 0 := by
  have hs (R : Finset (Fin 3)) : HasDerivAt
      (orbitEntry G S t (∑ i ∈ R, a i • spatialAxis i) x x)
      (I * ((∑ i ∈ R, -p i.castSucc * a i : ℝ) : ℂ)) 0 := by
    induction R using Finset.induction_on with
    | empty =>
      have he : orbitEntry G S t 0 x x = fun _ => G x (S t 0 x) :=
        funext fun r => by simp [orbitEntry]
      simpa [he] using hasDerivAt_const (0 : ℝ) (G x (S t 0 x))
    | @insert i R hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi]
      exact w.combined hg.carrier ht (scale_variation (h.space i) (a i)) ih
  have ha : (∑ i, a i • spatialAxis i) = a := by
    ext i
    simp [spatialAxis,Pi.single_apply]
  specialize hs Finset.univ
  rwa [ha,← pair_sum] at hs

end Axes
end ChargeLimit.Heat
