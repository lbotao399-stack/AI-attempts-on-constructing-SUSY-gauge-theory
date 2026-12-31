import ChargeLimit.FiveNodes
import ChargeLimit.Six

/-! Explicit interpolation of one equation at arbitrary parameters.
The bank of measurements is fixed before the coefficients are fitted. -/
noncomputable section
namespace ChargeLimit.Monomials
open Complex

inductive Kind where
  | linear
  | pure
  | mixed

def combine (k : Kind) (s : Fin 5 → ℂ) (z y w t : ℂ) : ℂ :=
  match k with
  | .linear => z*s 0 + y*s 1 + w*s 4
  | .pure => z*z*s 0 + y*y*s 1 + z*y*(s 2-s 0-s 1)
  | .mixed => z*star z*s 0 + y*star y*s 1 + t*s 4 +
      ((z*star y + y*star z)/2*(s 2-s 0-s 1) +
        I*(z*star y - y*star z)/2*(s 3-s 0-s 1))

structure Rule (k : Kind) (P : Formula) : Prop extends Row P where
  interpolate : ∀ z y w t, combine k (samples P) z y w t = P z y w t

namespace Rule

lemma congr {k : Kind} {P Q : Formula} (h : Rule k P) (he : ∀ z y w t, Q z y w t = P z y w t) :
    Rule k Q := by
  rw [show Q = P by funext z y w t; exact he z y w t]
  exact h

lemma first (a b c : ℂ) : Rule .linear fun z y w _ => z*a + y*b - w*c := by
  refine ⟨Monomials.first a b c,?_⟩
  intro z y w t
  simp [combine,samples]
  ring

lemma second (a b c : ℂ) : Rule .pure fun z y _ _ => z*z*a + z*y*b + y*y*c := by
  refine ⟨Monomials.second a b c,?_⟩
  intro z y w t
  simp [combine,samples]
  ring

lemma off_diagonal (p q b c : ℂ) :
    (p+q)/2*(b+c) + I*(p-q)/2*(-I*b+I*c) = p*b+q*c := by
  calc
    _ = (p+q)/2*(b+c) + I^2*(p-q)/2*(-b+c) := by ring
    _ = _ := by rw [I_sq]; ring

lemma mixed (a b c d e : ℂ) :
    Rule .mixed fun z y _ t => z*star z*a + z*star y*b + y*star z*c + y*star y*d - t*e := by
  refine ⟨Monomials.mixed a b c d e,?_⟩
  intro z y w t
  let P : Formula := fun z y _ t => z*star z*a + z*star y*b + y*star z*c + y*star y*d - t*e
  have h₂ : samples P 2 - samples P 0 - samples P 1 = b+c := by simp [samples,P]; ring
  have h₃ : samples P 3 - samples P 0 - samples P 1 = -I*b+I*c := by
    simp [samples,P]
    ring
  change combine .mixed (samples P) _ _ _ _ = _
  rw [combine,h₂,h₃,off_diagonal]
  simp [samples,P]
  ring

end Rule
end ChargeLimit.Monomials
