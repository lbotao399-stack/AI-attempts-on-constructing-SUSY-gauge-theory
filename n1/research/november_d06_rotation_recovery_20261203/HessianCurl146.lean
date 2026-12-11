import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace D06HessianCurl146

/-- Testing positivity of the unitary real family at -b/(2k)
in denominator-cleared form. -/
theorem masked_linear (a b k : ℝ) (hk : 0 < k)
    (h : ∀ u v : ℝ, 0 ≤ a*u^2 + b*u*v + k*v^2) : b^2 ≤ 4*a*k := by
  have hh := h (2*k) (-b)
  by_contra! bad
  nlinarith [mul_pos hk (sub_pos.mpr bad)]

/-- On common lifts, the moment difference at two anchors is a local displacement. -/
theorem first_curl {S : Type*} [CommRing S] (x y z h : S) :
    (z-y)*h-(z-x)*h=(x-y)*h := by ring

/-- Taylor coefficient cross check (all implicit phase factors multiply externally). -/
theorem third_curl {S : Type*} [CommRing S] (a d h : S) :
    (a+d)^3*h-a^3*h=3*d*(a^2*h)+3*d^2*(a*h)+d^3*h := by ring

theorem fourth_curl {S : Type*} [CommRing S] (a d h : S) :
    (a+d)^4*h-a^4*h=4*d*(a^3*h)+6*d^2*(a^2*h)+4*d^3*(a*h)+d^4*h := by ring

/-- Every moment vanishes in alternating two slots with the same anchor, including
different color directions on a single link. -/
theorem same_anchor {S : Type*} [CommRing S] (a u v : S) (n : ℕ) (ht : v=u) :
    a^n*v-a^n*u=0 := by rw [ht, sub_self]

/-- A same-link curvature read does not pair with a two-form having zero diagonal
link blocks; no orthogonal orbit projector inserted on either slot. -/
theorem frozen_pair {S ι : Type*} [CommRing S] [DecidableEq ι]
    (s : Finset ι) (c k : ι → ι → S) (hc : ∀ i, c i i=0)
    (hk : ∀ i j, i≠j → k i j=0) :
    ∑ i ∈ s, ∑ j ∈ s, c i j * k i j=0 := by
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : i=j
  · subst j; simp [hc]
  · simp [hk i j h]

/-- Covariant-cartesian wedge orientation followed by Cartan: (-i_X dy,dz)
= (dt,dz); an arbitrary field-dependent site test retains this term. -/
theorem cartan_sign {S : Type*} [CommRing S] (ix dt dz p : S) (hi : ix = -dt) :
    -ix*dz+p=dt*dz+p := by rw [hi, neg_neg]

/-- Site inverse extraction from the true signed decomposition.
No commutation of any input map with the site inverse. -/
theorem static_site {S : Type*} [AddCommGroup S]
    (R : S →+ S) (src curv good freq out : S)
    (eqn : out=R (src-(curv-good+freq))) :
    out-R src = -R (curv-good+freq) := by
  rw [eqn, map_sub]
  abel

/-- The only marginal physical contour exponents. -/
theorem price_bare (η : ℚ) :
    1+2+2+4+15/32-9-15/32-3*η = -3*η := by ring

theorem price_penalty (η : ℚ) :
    2-3+4+2+4+15/32-9-15/32-3*η = -3*η := by ring

theorem pin_balance (β ℓ A : ℝ) (h : A=β*ℓ^6) :
    A=(β*ℓ^4)*ℓ^2 := by rw [h]; ring

#print axioms static_site
#print axioms price_bare
#print axioms price_penalty
#print axioms pin_balance
#print axioms masked_linear
#print axioms first_curl
#print axioms third_curl
#print axioms fourth_curl
#print axioms same_anchor
#print axioms frozen_pair
#print axioms cartan_sign
end D06HessianCurl146
