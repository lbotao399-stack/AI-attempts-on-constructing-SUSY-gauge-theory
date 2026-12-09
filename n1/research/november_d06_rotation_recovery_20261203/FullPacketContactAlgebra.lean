import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! D06: finite algebra only. No estimates for Wilson data or limiting measures.
Along an occupied eigenbasis the first and second derivatives of exterior
multiplication are the jets of ∏ᵢ(1+t hᵢ). The second jet is not the square
of the first. The ordered word lemmas do not assume source/mass commute. -/
namespace FullPacketContact
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- Product rule at zero, constant term one. -/
def jets {R : Type*} [CommRing R] : List R → R × R
  | [] => (0,0)
  | h :: hs => (h+(jets hs).1, (jets hs).2+2*h*(jets hs).1)

theorem occupiedJets {R : Type*} [CommRing R] (l : List R) :
    (jets l).1 = l.sum ∧ (jets l).2 = l.sum^2 - (l.map (fun x => x^2)).sum := by
  induction l with
  | nil => simp [jets]
  | cons a l ih =>
    constructor
    · simp [jets, ih.1]
    · simp only [jets, List.sum_cons, List.map_cons, ih.1, ih.2]; ring

open Polynomial
noncomputable def occupiedProduct {R : Type*} [CommRing R] : List R → Polynomial R
  | [] => 1
  | a :: l => (1+C a*X)*occupiedProduct l

/-- Formal derivatives of the actual occupied-sector generating polynomial. -/
theorem productDerivatives {R : Type*} [CommRing R] (l : List R) :
    (occupiedProduct l).eval 0 = 1 ∧
    (derivative (occupiedProduct l)).eval 0 = (jets l).1 ∧
    (derivative (derivative (occupiedProduct l))).eval 0 = (jets l).2 := by
  induction l with
  | nil => simp [occupiedProduct, jets]
  | cons a l ih =>
    rcases ih with ⟨h0,h1,h2⟩
    simp [occupiedProduct,jets,derivative_mul,h0,h1,h2]
    ring

/-- Rank bound for dΓ(H): list contains occupied nonzero eigenvalues only. -/
theorem occupiedBounds (l : List F) (K : F) (h : ∀ x ∈ l, -K ≤ x ∧ x ≤ K) :
    -(l.length:F)*K ≤ l.sum ∧ l.sum ≤ l.length*K := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hb⟩ := h a (by simp)
    obtain ⟨hc, hd⟩ := ih (fun x hx => h x (by simp [hx]))
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    constructor <;> linarith

theorem rankSix (l : List F) (K : F) (hk : 0 ≤ K) (hr : l.length ≤ 6)
    (h : ∀ x ∈ l, -K ≤ x ∧ x ≤ K) : -6*K ≤ l.sum ∧ l.sum ≤ 6*K := by
  obtain ⟨ha,hb⟩ := occupiedBounds l K h
  have hl : (l.length:F) ≤ 6 := by exact_mod_cast hr
  constructor <;> nlinarith only [ha,hb,mul_nonneg (sub_nonneg.mpr hl) hk]

/-- Congruence-compressed difference: u denotes the rooted map, v its adjoint;
v*u need not commute with u*v (square-matrix embedding). -/
theorem rankContactWord {R : Type*} [Ring R] (u v b : R) :
    (u*v)^2 - u*b*v = u*(v*u-b)*v := by noncomm_ring

theorem centeredContact {R : Type*} [CommRing R] (a q z : R) :
    (a^2-q-z^2)+q = a^2-z^2 := by ring

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem equalTimeCoefficient (c d : F) :
    -(6*(c+d)^2)+(2*d)*(6*(c+d))=6*(d^2-c^2) := by ring

/-- Sum of two real quadratures cancels the cross terms for complex lobes
(ar,ai) and (br,bi), with cos/2 and sin/(2i) decomposition. -/
theorem realQuadratures (ar ai br bi : F) :
    ((ar+br)/2)^2+((ai+bi)/2)^2+((ai-bi)/2)^2+((ar-br)/2)^2 =
    (ar^2+ai^2+br^2+bi^2)/2 := by ring

/-- Actual numerator algebra: x=b, u=cosh E, s² spatial sine norm;
c=(b-u)/(2b sinh E), d=1/(2b), v_j=sin p_j/(2b sinh E). -/
theorem shellIdentity {R : Type*} [CommRing R] (b u s m : R)
    (h : 2*b*u=1+b^2+s) (h' : m=u^2-1) :
    (b-u)^2+s=m := by linear_combination -h - h'

/-- Gram sign: normalized four-component row, with sign reversed on c.
Then d,e times these unit rows gives the original W/6. -/
theorem positiveKernel (c x y z C X Y Z d e : F)
    (hd : 0 ≤ d) (he : 0 ≤ e) (h : c^2+x^2+y^2+z^2=1)
    (H : C^2+X^2+Y^2+Z^2=1) :
    0 ≤ 6*(d*e+(d*x)*(e*X)+(d*y)*(e*Y)+(d*z)*(e*Z)-(d*c)*(e*C)) := by
  have ha : 0 ≤ 1+x*X+y*Y+z*Z-c*C := by
    nlinarith only [h,H,sq_nonneg (x+X),sq_nonneg (y+Y),
      sq_nonneg (z+Z),sq_nonneg (c-C)]
  nlinarith only [mul_nonneg (mul_nonneg hd he) ha]

omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem prolateNumerator (r q k : F) :
    2*r*q + (r^2+q^2-k^2) = (r+q)^2-k^2 := by ring

def profile (v k : F) : F := v^3-3*k^2*v+2*k^3
omit [LinearOrder F] [IsStrictOrderedRing F] in
theorem fullThreshold (v k : F) : profile v k = (v-k)^2*(v+2*k) := by
  unfold profile; ring
theorem radialPrimitive (k : F) :
    (k^3/3-3*k^5/5+k^6/3)* (1/32:F) =
    (5*k^3-9*k^5+5*k^6)/480 := by ring
theorem integratedCoefficient :
    ((1/3:F)-3/5+1/3)/32 = 1/480 := by norm_num

def scalarJ (v k : F) : F := v^5/20 - k^2*v^3/6 + 23*k^4*v/60 - 4*k^5/15
theorem scalarThreshold (v k : F) : scalarJ v k =
    (v-k)*(3*v^4+3*k*v^3-7*k^2*v^2-7*k^3*v+16*k^4)/60 := by
  unfold scalarJ; ring
theorem scalarDensity (x k : F) :
    x^4/4-k^2*x^2/2+23*k^4/60 = (x^2-k^2)^2/4+2*k^4/15 := by ring

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- Fock covariance from the thermal log jet, for an additive functional.
Conjugation into the genuine transfer fiber precedes applying the functional. -/
theorem contactExpectation {A : Type*} [Ring A] (φ : A →+ F) (M Q : A) :
    (φ (M^2-Q) - (φ M)^2) + φ Q = φ (M^2) - (φ M)^2 := by
  rw [map_sub]; ring

/-- Spin-colour Majorana factor; the direction sign comes from reversal. -/
theorem majoranaRotation : -(1/2:F)*12*(-1)/4 = 3/2 := by norm_num

theorem scalarAboveThreshold (k t : F) : scalarJ (k+t) k =
    2*k^4*t/15 + k^2*t^3/3 + k*t^4/4 + t^5/20 := by unfold scalarJ; ring

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- Four-dimensional shell cost near the collision: cell count d³,
kernel remainder d⁻⁷, and test starting at order four. -/
theorem collisionShell (g d : F) (hg : g ≠ 0) (hd : d ≠ 0) :
    g⁻¹^2*d^3*d⁻¹^7*(g*d)^4 = g^2 := by field_simp

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- Riemann rescaling of the leading complete kernel of power six. -/
theorem leadingScale (g d : F) (hg : g ≠ 0) (hd : d ≠ 0) :
    g⁻¹^2*d⁻¹^6 = g^4*(g*d)⁻¹^6 := by field_simp

#print axioms scalarAboveThreshold
#print axioms collisionShell
#print axioms leadingScale
#print axioms majoranaRotation
#print axioms contactExpectation
#print axioms productDerivatives
#print axioms occupiedJets
#print axioms occupiedBounds
#print axioms rankSix
#print axioms rankContactWord
#print axioms centeredContact
#print axioms equalTimeCoefficient
#print axioms realQuadratures
#print axioms shellIdentity
#print axioms positiveKernel
#print axioms prolateNumerator
#print axioms fullThreshold
#print axioms radialPrimitive
#print axioms integratedCoefficient
#print axioms scalarThreshold
#print axioms scalarDensity
end FullPacketContact
