import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Finite identities only: the two half-cylinders must be physical *integer*
words, the sharp B numerator is different from a projected A, and the DD
weight vanishes sufficiently rapidly at the small-r endpoint. No path
integral, thermal moment or uniform rotation theorem is assumed/proved here. -/
namespace D06ElectricApplications

theorem halfWords (M s : ℕ) (hs : s ≤ 2*M) :
    s/2 ≤ M ∧ (s+1)/2 ≤ M ∧ s/2+(s+1)/2=s ∧
      (M-s/2)+(M-(s+1)/2)=2*M-s := by omega

theorem forwardPower {R : Type*} [CommMonoid R] (i r : R) (s v : ℕ) :
    (r*i)^s*i^v = r^s*i^(s+v) := by rw [mul_pow, pow_add, mul_assoc]

theorem backwardPower {R : Type*} [CommMonoid R] (j r : R) (s v : ℕ) :
    j^s*(r*j)^v = r^v*j^(s+v) := by
  rw [mul_pow,pow_add]; ac_rfl

theorem pairPolarization {R : Type*} [Ring R] [StarRing R] (a b c d : R) :
    star a*b-star c*d = star (a-c)*b+star c*(b-d) := by
  rw [star_sub]; noncomm_ring

/-- Cyclic four-term HS polarization, without commuting P with a marked step. -/
theorem sharpSewnExpansion {R : Type*} [Ring R] [StarRing R]
    (tr : R →+ R) (B P T : R) (hP : star P=P) :
    tr ((B-P*B*P)*T*star (B-P*B*P)) =
    tr (B*T*star B) - tr (P*B*P*T*star B) -
    tr (B*T*P*star B*P) + tr (P*B*P*T*P*star B*P) := by
  simp only [star_sub, star_mul, hP, ← map_sub, ← map_add]
  congr 1
  noncomm_ring

variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- Multiplication of the row weight by one, not N, powers of the spectral
ratio follows from sandwiching B by the two original half-steps. -/
theorem markedPower (i j Z v : F) (n : ℕ) (hi : i ≠ 0) (hj : j ≠ 0) (hz : Z ≠ 0) :
    i^(n+2)/Z * (j/i) * (v/(i*j)) = i^n/Z*v := by
  rw [pow_add]; field_simp [hi,hj,hz]

/-- Elementary form of the small-r estimate s=(1-r)^2/r ≥1/(4r). -/
theorem ddSmallDen (r : F) (hr : 0 < r) (hh : r ≤ 1/2) :
    1/4 ≤ r*((1-r)^2/r) := by
  have hp := mul_nonneg (show 0 ≤ 1/2-r by linarith) (show 0 ≤ 3/2-r by linarith)
  have he : r*((1-r)^2/r)=(1-r)^2 := by field_simp [ne_of_gt hr]
  rw [he]; nlinarith only [hp]

theorem productLower (x y z b : F) (hb : 0 ≤ b) (hx : b ≤ x) (hy : b ≤ y)
    (hz : b ≤ z) : b^3 ≤ x*y*z := by
  calc
    b^3 = (b*b)*b := by ring
    _ ≤ (x*y)*z := mul_le_mul (mul_le_mul hx hy hb (le_trans hb hx)) hz hb
      (mul_nonneg (le_trans hb hx) (le_trans hb hy))

theorem ddRatioSmall (r u a d e f : F) (hr : 0 < r) (hd : 1/4 ≤ r*d)
    (he : 1/4 ≤ r*e) (hf : 1/4 ≤ r*f) (hu : u ≤ 1) :
    a^2*r*u / ((r*d)*(r*e)*(r*f)) ≤ 64*a^2*r := by
  have h := productLower (r*d) (r*e) (r*f) (1/4) (by norm_num) hd he hf
  have h' : 1/64 ≤ (r*d)*(r*e)*(r*f) := by norm_num at h ⊢; linarith
  have horm : 0 ≤ a^2*r := mul_nonneg (sq_nonneg _) hr.le
  apply (div_le_iff₀ (by linarith only [h'])).2
  have h1 := mul_le_mul_of_nonneg_left hu horm
  have h2 := mul_le_mul_of_nonneg_left h' (show 0 ≤ 64*(a^2*r) by linarith)
  linarith only [h1,h2]

/-- Large-r bound h/r ≤ 4 a² / b³ at b=a² Z_min. -/
theorem ddRatioLarge (r u a d e f b : F) (hr : 1/2 ≤ r) (hb : 0 < b)
    (hd : b ≤ d) (he : b ≤ e) (hf : b ≤ f) (hu : u ≤ 1) :
    a^2*u / (r^2*(d*e*f)) ≤ 4*a^2 / b^3 := by
  have h := productLower d e f b hb.le hd he hf
  have hr' : 1/4 ≤ r^2 := by
    have h1 := mul_nonneg (show 0 ≤ r-1/2 by linarith) (show 0 ≤ r+1/2 by linarith)
    nlinarith only [h1]
  have hprod := mul_le_mul hr' h (pow_nonneg hb.le 3) (sq_nonneg r)
  have hpos : 0 < (1/4:F)*b^3 := mul_pos (by norm_num) (pow_pos hb 3)
  rw [div_le_div_iff₀ (lt_of_lt_of_le hpos hprod) (pow_pos hb 3)]
  have h1 := mul_le_mul_of_nonneg_left hu (mul_nonneg (sq_nonneg a) (pow_nonneg hb.le 3))
  have h2 := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 4*a^2 by nlinarith [sq_nonneg a])
  linarith only [h1,h2]

/-- Exact polynomial T₂ at b=1/β from the given radial operator applied to
T₁. Derivatives of T₁ are written explicitly; no probability interpretation
is formalized here. -/
theorem casimirT2 (y b : F) :
    let T := (3-2*y+b*(y^2-3*y))/4;
    let D := (-2+b*(2*y-3))/4;
    let DD := b/2;
    -4*((2*y-b*y^2)*(DD-2*D+T)+3*(1-b*y)*(D-T)) =
      15 - 20*y + 4*y^2 + b*(9-46*y+30*y^2-4*y^3) +
        b^2*(y^4-10*y^3+23*y^2-9*y) := by dsimp; ring

theorem coincidentValues :
    (15/16:F)-(5/4)*(3/4)+(1/4)*(15/16)=15/64 ∧
    (15/64:F)-(3/8)^2=3/32 := by constructor <;> norm_num

/-- Scalar convex tangent of x^(n+1) at a; valid even if x<a.
Summing this over cross-eigenbasis squared overlaps yields the trace version;
no operator monotonicity of high powers is implied. -/
theorem powerTangent (n : ℕ) (a x : F) (ha : 0 ≤ a) (hx : 0 ≤ x) :
    a^(n+1)+((n:F)+1)*a^n*(x-a) ≤ x^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := mul_le_mul_of_nonneg_left ih hx
    have hs := mul_nonneg (mul_nonneg (show 0 ≤ (n:F)+1 by positivity) (pow_nonneg ha n))
      (sq_nonneg (x-a))
    push_cast at *
    simp only [pow_succ] at hm ⊢
    nlinarith only [hm,hs]

/-- Squared square-root Gibbs error for even time extent, derived from the
scalar supporting line without assuming high powers are operator monotone. -/
theorem evenHalfPower (k : ℕ) (x y : F) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x^(k+1)-y^(k+1))^2 ≤ y^(2*(k+1))+(2*((k:F)+1)-1)*x^(2*(k+1)) -
      2*((k:F)+1)*x^(2*(k+1)-1)*y := by
  have ht := mul_le_mul_of_nonneg_left (powerTangent k x y hx hy) (pow_nonneg hx (k+1))
  have he : 2*(k+1)=(k+1)+(k+1) := by omega
  have he' : 2*(k+1)-1=k+(k+1) := by omega
  rw [he',he, pow_add y (k+1) (k+1), pow_add x (k+1) (k+1), pow_add x k (k+1)]
  simp only [pow_succ] at ht ⊢
  nlinarith only [ht]

/-- Abstract finite numerator identity for the lifted genuine mass tangent.
The supplied factorization S P = V Y is the polar square-root relation. -/
theorem genuineTangent {R : Type*} [Ring R] [StarRing R]
    (S P V Y A : R) (hS : star S=S) (hP : star P=P) (hY : star Y=Y)
    (h : S*P=V*Y) : P*(S*A*S)*P = Y*(star V*A*V)*Y := by
  have ht := congrArg star h
  simp only [star_mul,hP,hS,hY] at ht
  calc
    _ = P*S*A*(S*P) := by noncomm_ring
    _ = (Y*star V)*A*(V*Y) := by rw [ht,h]
    _ = _ := by noncomm_ring

/-- Characteristic-function traces on the lifted support; the compressed
insertion is V* A V. This algebra does not assert a norm-Lipschitz theorem. -/
theorem liftedModularTrace {R : Type*} [Ring R] [StarRing R]
    (tr : R →+ R) (cyc : ∀ a b : R, tr (a*b)=tr (b*a)) (V A U W : R) :
    tr ((V*U*star V)*A*(V*W*star V)*star A) =
    tr (U*(star V*A*V)*W*star (star V*A*V)) := by
  simp only [star_mul,star_star]
  calc
    _ = tr (V*(U*star V*A*V*W*star V*star A)) := by congr 1; noncomm_ring
    _ = tr ((U*star V*A*V*W*star V*star A)*V) := cyc _ _
    _ = _ := by congr 1; noncomm_ring

#print axioms evenHalfPower
#print axioms genuineTangent
#print axioms liftedModularTrace
#print axioms halfWords
#print axioms forwardPower
#print axioms backwardPower
#print axioms pairPolarization
#print axioms sharpSewnExpansion
#print axioms markedPower
#print axioms ddSmallDen
#print axioms productLower
#print axioms ddRatioSmall
#print axioms ddRatioLarge
#print axioms casimirT2
#print axioms coincidentValues
#print axioms powerTangent
end D06ElectricApplications
