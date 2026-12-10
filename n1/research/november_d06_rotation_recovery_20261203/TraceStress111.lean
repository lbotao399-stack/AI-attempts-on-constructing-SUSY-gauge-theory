import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing

namespace D06.TraceStress111
-- Unnormalized finite operator identities; the factors 1/2 are applied in the note.
theorem doubleAnticommutator {R : Type*} [Ring R] (p a b:R) :
    (p*a+a*p)*b + b*(p*a+a*p) -
      (p*(a*b+b*a)+(a*b+b*a)*p) =
      a*(p*b-b*p)-(p*b-b*p)*a := by noncomm_ring

theorem diagonalExpansion {R : Type*} [Ring R] (w c n : R)
    (hc : c=1-w) (hn : n*n=c*c-1) :
    -(n*n)=w+w-w*w := by
  rw [hn,hc]
  noncomm_ring

theorem traceContact (e q r m d mu : ℝ)
    (he : e= -d*mu) :
    -e+m*q-r=m*q-r+d*mu := by rw [he]; ring

#print axioms doubleAnticommutator
#print axioms diagonalExpansion
#print axioms traceContact
end D06.TraceStress111
