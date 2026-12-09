import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! R96 independent endpoint variant. Exact ordered products and powers
only. No formalized Wilson probability estimate or physical transfer result. -/
namespace D06R96Endpoint

/-- Right-hand substitution only. The site-fiber chirality o is kept on
the far right. No commutation of o with any insertion or band is assumed.
Rectangular maps can be included in the two diagonal blocks of one ring. -/
theorem mixedBornOrdered {R : Type*} [Ring R] (yStar i h g p e y o : R)
    (hy : y=h*g-e) (hih : i*h=p) (hpg : p*g=g) :
    yStar*i*y*o=yStar*g*o-yStar*i*e*o := by
  rw [hy]
  calc
    _ = yStar*(i*h)*g*o-yStar*i*e*o := by noncomm_ring
    _ = _ := by rw [hih, mul_assoc yStar p g, hpg]

/-- The candidate uses the equivalent left-hand substitution after adjoint.
The chirality o stays on the right, with no cyclic trace step needed. -/
theorem mixedBornLeft {R : Type*} [Ring R] (yStar i h gStar p eStar y o : R)
    (hy : yStar=gStar*h-eStar) (hhi : h*i=p) (hpy : p*y=y) :
    yStar*i*y*o=gStar*y*o-eStar*i*y*o := by
  rw [hy]
  calc
    _ = gStar*(h*i)*y*o-eStar*i*y*o := by noncomm_ring
    _ = _ := by rw [hhi,mul_assoc gStar p y,hpy]

/-- The two commuting factors are the inverse and spectral projection,
not the source chirality; thus all cross-band insertions vanish. -/
theorem mixedNoCross {R : Type*} [Ring R] (l p i q r o : R)
    (hp : p*i=i*p) (hz : p*q=0) :
    l*p*i*q*r*o=0 := by
  calc
    _ = l*(p*i)*q*r*o := by noncomm_ring
    _ = l*i*(p*q)*r*o := by rw [hp]; noncomm_ring
    _ = _ := by rw [hz]; simp

theorem holderReciprocal : (1/6:ℚ)+(1/3)=1/2 := by norm_num

theorem gainNormPowers :
    (1/(2*(1:ℚ)))/2=1/4 ∧
    (1/(2*(2:ℚ)))/2=1/8 ∧
    (1/(2*(3:ℚ)))/2=1/12 ∧
    2*(1/8:ℚ)-1 = -3/4 := by norm_num

theorem lowBandDomination (s : ℝ) (hs : 0 ≤ s) (h1 : s ≤ 1) :
    s^3 ≤ s := by
  have h2 := mul_le_mul_of_nonneg_right h1 hs
  have h3 := mul_le_mul_of_nonneg_right h2 hs
  calc
    s^3 = (s*s)*s := by ring
    _ ≤ 1*s*s := h3
    _ ≤ s := by nlinarith [h2]

theorem splitPowers :
    (1/2:ℚ)+(3/5)*(1/12)=11/20 ∧ 1-(3/5:ℚ)*(3/4)=11/20 ∧
    (2:ℚ)*(11/20)=11/10 ∧ 11/10-(1/3:ℚ)=23/30 ∧
    0<(1/12:ℚ) ∧ 0<(3/4:ℚ) ∧ (3/5:ℚ)<1 := by norm_num

theorem generalSplit (q : ℚ) (hq : 1/6<q) (hq' : q≤1/3) :
    0<q-1/6 ∧ 0<1-q ∧
    (q-1/6)+(1-q)=5/6 ∧
    1/2+(3/5)*(q-1/6)=2/5+3*q/5 ∧
    1-(3/5)*(1-q)=2/5+3*q/5 := by
  refine ⟨by linarith,by linarith,by ring,by ring,by ring⟩

theorem mixedHigherBand (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p ≤ q) : p*p ≤ q*q := by
  exact mul_le_mul hpq hpq hp hq

#print axioms mixedBornOrdered
#print axioms mixedBornLeft
#print axioms generalSplit
#print axioms mixedNoCross
#print axioms holderReciprocal
#print axioms gainNormPowers
#print axioms lowBandDomination
#print axioms splitPowers
#print axioms mixedHigherBand
end D06R96Endpoint
