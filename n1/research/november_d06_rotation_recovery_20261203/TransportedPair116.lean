import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NoncommRing

/-! R116 finite checked algebra; no analytic transfer or elliptic estimate axiomatized. -/
namespace D06R116Transport

theorem two_coordinate_jet (β t u v k s δ : ℝ)
    (hb : β ≠ 0)
    (hs : s = -(β/4)*δ*t*k + β^2/4*u*v*k) :
    u*v*k = 4/β^2*s+δ*t*k/β := by
  rw [hs]
  field_simp
  ring

theorem trace_square_jet (β t k su sd : ℝ)
    (hunit : t^2 + su = 1) (hs : su*k = 4/β^2*sd+3*t*k/β) :
    t^2*k = k-4/β^2*sd-3*t*k/β := by
  nlinarith [congrArg (fun x : ℝ => x*k) hunit]

theorem trace_vector_jet (β t u k d dt : ℝ) (hb : β ≠ 0)
    (hd : d=-(β/2)*u*k) (hdt : dt= -u*k/2-β*t*u*k/2) :
    t*u*k = -(2/β)*dt+2/β^2*d := by
  rw [hd,hdt]
  field_simp
  ring

theorem sharp_chord_margin (u : ℝ) (hu : 0 ≤ u) (hU : u ≤ 27/50) :
    2*(Real.sqrt ((49/50)^2+(1+49/50)*u^2)-49/50) ≤ (97/100)*u := by
  let s : ℝ := 49/50
  let c : ℝ := 97/200
  have hs : 0 ≤ s+c*u := by dsimp [s,c]; positivity
  have hx : 0 ≤ s^2+(1+s)*u^2 := by dsimp [s]; positivity
  have hm : (1+s-c^2)*u ≤ 2*s*c := by dsimp [s,c]; nlinarith
  have hsq : s^2+(1+s)*u^2 ≤ (s+c*u)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hm hu]
  have hr : Real.sqrt (s^2+(1+s)*u^2) ≤ s+c*u := by
    have hnn : 0 ≤ Real.sqrt (s^2+(1+s)*u^2) := Real.sqrt_nonneg _
    by_contra! hh
    have hpos : 0 < Real.sqrt (s^2+(1+s)*u^2)+(s+c*u) := by linarith
    have hprod := mul_pos (sub_pos.mpr hh) hpos
    nlinarith [Real.sq_sqrt hx]
  dsimp [s,c] at hr ⊢
  linarith

theorem angular_prices (f : ℝ) (_hf : 0 ≤ f) (hF : f ≤ 1/2048) :
    (1-f)*(97/100)+f*2 < (98/100) ∧
    (98/100 : ℝ) < 99/100 ∧
    (99/100:ℝ)*(27/50) > 13/25 ∧
    (2:ℝ)*(13/25)*4-1 > 3 := by
  constructor
  · nlinarith
  · norm_num

theorem stable_pair_identity (p q qN qNm a b s d : ℝ)
    (ha : a=s+d) (hb : b=s-d) :
    p*((1+qN)*a*b-q*a^2-qNm*b^2) =
    p*((1-q-qNm+qN)*s^2-(1+qN+q+qNm)*d^2+
      2*(qNm-q)*s*d) := by rw [ha,hb]; ring

theorem gap_cross_square (r n a b : ℝ) (hr : 0 ≤ r)
    (hra : r ≤ n*a) (hrb : r ≤ b) (_hb : 0 ≤ b) :
    r^2 ≤ n*(a*b) := by
  calc
    r^2 = r*r := by ring
    _ ≤ (n*a)*b := mul_le_mul hra hrb hr (le_trans hr hra)
    _ = n*(a*b) := by ring

theorem stable_pair_young (D n r s d : ℝ)
    (hD : 0 ≤ D) (hn : 0 ≤ n) (hr : r^2 ≤ n*D) :
    D*s^2 + 2*r*s*d - 4*d^2 ≥ (D/2)*s^2-(4+2*n)*d^2 := by
  by_cases h : D=0
  · subst D
    have hz : r=0 := by nlinarith [sq_nonneg r]
    rw [hz]
    nlinarith [mul_nonneg hn (sq_nonneg d)]
  · have hp : 0 < D := lt_of_le_of_ne hD (Ne.symm h)
    have hs : 0 ≤ (D*s+2*r*d)^2 := sq_nonneg _
    have hm : r^2*d^2 ≤ n*D*d^2 := mul_le_mul_of_nonneg_right hr (sq_nonneg d)
    have hh : 0 ≤ D*(D/2*s^2+2*r*s*d+2*n*d^2) := by nlinarith
    have ht : 0 ≤ D/2*s^2+2*r*s*d+2*n*d^2 :=
      nonneg_of_mul_nonneg_right hh hp
    linarith

theorem hermitian_approx_error (x s d a b : ℝ)
    (ha : a=s+d) (hb : b=s-d) :
    (x-a)^2+(x-b)^2=2*(x-s)^2+2*d^2 := by rw [ha,hb]; ring

theorem variance_approx (x s D : ℝ) (hD : 0 ≤ D) :
    D*x^2 ≤ 2*D*s^2+2*D*(x-s)^2 := by
  have hh := mul_nonneg hD (sq_nonneg (x-2*s))
  nlinarith

theorem relative_skew_square {R : Type*} [Ring R] (A Ast B U : R)
    (hA : A=B+U) (hAst : Ast=B-U) :
    A*A+Ast*Ast-2*(A*Ast)=4*(U*U)+2*(B*U-U*B) := by
  rw [hA,hAst]
  noncomm_ring

#print axioms two_coordinate_jet
#print axioms trace_square_jet
#print axioms trace_vector_jet
#print axioms sharp_chord_margin
#print axioms angular_prices
#print axioms stable_pair_identity
#print axioms gap_cross_square
#print axioms stable_pair_young
#print axioms hermitian_approx_error
#print axioms variance_approx
#print axioms relative_skew_square
end D06R116Transport
