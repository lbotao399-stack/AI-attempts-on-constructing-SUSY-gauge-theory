import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped BigOperators
namespace D06R133DiagonalTangent

/-- True pair at two adjacent site centers, repeated-cut trace and Haar. -/
theorem native_source_match
    (a b Q C1 tr β : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    let c := (a^2+b^2)/(2*a*b)
    let s := (a^2-b^2)/(2*a*b)
    c^2 * Q/(2*β) + c*C1 + (3*c^2/8-3/4)*tr =
      c*(c*(Q/(2*β)-3*tr/8)+C1) + 3/4*s^2*tr := by
  dsimp only
  have hh : ((a^2+b^2)/(2*a*b))^2-((a^2-b^2)/(2*a*b))^2=1 := by
    field_simp
    ring
  have he : ((a^2+b^2)/(2*a*b))^2 = ((a^2-b^2)/(2*a*b))^2 + 1 := by linarith
  calc
    _ = ((a^2+b^2)/(2*a*b))*
          (((a^2+b^2)/(2*a*b))*(Q/(2*β)-3*tr/8)+C1)
          + 3/4*(((a^2+b^2)/(2*a*b))^2-1)*tr := by ring
    _ = _ := by rw [hh |> sub_eq_iff_eq_add.mp]; ring

/-- Stabilized finite spectral-cut logarithmic tangent. Here δ is the actual
    difference of the logs, entering through the divided difference. -/
theorem logarithmic_source_multiplier
    (a b δ d : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hgap : a^2-b^2 ≠ 0) (hδ : δ ≠ 0) :
    (a^2+b^2)/(2*a*b) * (d/(a*b)) =
      ((a^2/b^2-b^2/a^2)/2)/δ * (δ*d/(a^2-b^2)) := by
  field_simp
  ring

/-- The exact trace residual is at least two powers of h.
    On bounded bands its h² oscillator weight buys the extra W² factor. -/
theorem trace_residual_paid
    (h W H K : ℝ) (hh : 0 ≤ h) (hH : h ≤ H) (hW : 0 < W) (hK : 0 ≤ K)
    (hk : K ≤ W^2/(W^2+h^2)) :
    K*h^6 ≤ W^2*H^2*h^2 := by
  have hden : 0 < W^2+h^2 := by positivity
  have hs : h^2 ≤ H^2 := by nlinarith
  have hk' : K*(W^2+h^2) ≤ W^2 := (le_div_iff₀ hden).mp hk
  have hhK : K*h^2 ≤ W^2 := by
    have hnon : 0 ≤ K*W^2 := by positivity
    nlinarith
  calc
    K*h^6 = (K*h^2)*h^2*h^2 := by ring
    _ ≤ W^2*h^2*h^2 := by gcongr
    _ ≤ W^2*H^2*h^2 := by gcongr

/-- The genuine uniform flip's [X,S] factors through the gauge convolution
    commutator after actual held Gaussian commutation C D = D C. -/
theorem native_flip_commutator {R : Type*} [Ring R]
    (k C K D : R) (hk : k*k=K) (hc : C*D=D*C) :
    (k*C*k)*(k*C*D*k) - (k*C*D*k)*(k*C*k)
      = k*C*(K*D-D*K)*C*k := by
  calc
    _ = k*C*(k*k)*(C*D)*k-k*C*D*(k*k)*C*k := by noncomm_ring
    _ = k*C*K*(D*C)*k-k*C*D*K*C*k := by rw [hk,hc]
    _ = _ := by noncomm_ring

/-- Unweighted temporal hopping tangent is an anticommutator,
    not a commuting spectral function. -/
theorem hopping_commutator {R : Type*} [Ring R] (X n : R) :
    X*(n*X+X*n)-(n*X+X*n)*X = X^2*n-n*X^2 := by
  noncomm_ring

#print axioms native_source_match
#print axioms logarithmic_source_multiplier
#print axioms trace_residual_paid
#print axioms native_flip_commutator
#print axioms hopping_commutator
end D06R133DiagonalTangent
