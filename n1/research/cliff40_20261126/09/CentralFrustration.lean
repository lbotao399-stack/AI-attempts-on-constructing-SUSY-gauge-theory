import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace CentralFrustration

/-- Scalar last step of the four-spin frustrated face Cauchy bound. -/
theorem face_cauchy (a b : ℝ) (_ha : 0 ≤ a) (_hb : 0 ≤ b)
    (h : a^2+b^2=4) : a+b ≤ 2*Real.sqrt 2 := by
  have hs : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have hr : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hh : 0 ≤ (a-b)^2 := sq_nonneg (a-b)
  nlinarith [sq_nonneg (a-b)]

/-- Equality in the norm sum forces equal norms, independently of vector representation. -/
theorem face_cauchy_equal (a b : ℝ) (h : a^2+b^2=4)
    (he : a+b=2*Real.sqrt 2) : a=b := by
  have hs : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have hh : (a+b)^2=8 := by rw [he]; nlinarith
  have hz : (a-b)^2=0 := by nlinarith
  nlinarith [sq_nonneg (a-b)]

/-- Exact four-vector SOS identity. The sum of the norm squares of the
two linear residuals certifies the frustrated-plaquette energy bound. -/
theorem face_sos_point (a b c d : ℝ) :
    (a+c-Real.sqrt 2*b)^2+(c-a-Real.sqrt 2*d)^2 =
    2*(a^2+b^2+c^2+d^2)-2*Real.sqrt 2*(b*(a+c)+d*(c-a)) := by
  have hs : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  calc
    _ = 2*(a^2+c^2)+(Real.sqrt 2)^2*(b^2+d^2)-2*Real.sqrt 2*(b*(a+c)+d*(c-a)) := by ring
    _ = _ := by rw [hs]; ring

theorem face_sos {ι : Type*} [Fintype ι] (v0 v1 v2 v3 : ι → ℝ)
    (h0 : ∑ i, (v0 i)^2 = 1) (h1 : ∑ i, (v1 i)^2 = 1)
    (h2 : ∑ i, (v2 i)^2 = 1) (h3 : ∑ i, (v3 i)^2 = 1) :
    (∑ i, ((v0 i+v2 i-Real.sqrt 2*v1 i)^2+
             (v2 i-v0 i-Real.sqrt 2*v3 i)^2)) =
    8-2*Real.sqrt 2* ∑ i, (v1 i*(v0 i+v2 i)+v3 i*(v2 i-v0 i)) := by
  simp_rw [face_sos_point]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp_rw [Finset.sum_add_distrib]
  rw [h0,h1,h2,h3]
  ring

theorem frustrated_face_bound {ι : Type*} [Fintype ι] (v0 v1 v2 v3 : ι → ℝ)
    (h0 : ∑ i, (v0 i)^2 = 1) (h1 : ∑ i, (v1 i)^2 = 1)
    (h2 : ∑ i, (v2 i)^2 = 1) (h3 : ∑ i, (v3 i)^2 = 1) :
    (∑ i, (v1 i*(v0 i+v2 i)+v3 i*(v2 i-v0 i))) ≤ 2*Real.sqrt 2 := by
  have hs : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hn : 0 ≤ ∑ i, ((v0 i+v2 i-Real.sqrt 2*v1 i)^2+
             (v2 i-v0 i-Real.sqrt 2*v3 i)^2) :=
    Finset.sum_nonneg fun i _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [face_sos v0 v1 v2 v3 h0 h1 h2 h3] at hn
  by_contra! hbad
  have ht := mul_lt_mul_of_pos_left hbad hp
  nlinarith

/-- Equality forces both linear residuals to vanish at every coordinate. -/
theorem frustrated_face_equal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v0 v1 v2 v3 : ι → ℝ)
    (h0 : ∑ i, (v0 i)^2 = 1) (h1 : ∑ i, (v1 i)^2 = 1)
    (h2 : ∑ i, (v2 i)^2 = 1) (h3 : ∑ i, (v3 i)^2 = 1)
    (he : (∑ i, (v1 i*(v0 i+v2 i)+v3 i*(v2 i-v0 i))) = 2*Real.sqrt 2) :
    ∀ i, v0 i+v2 i=Real.sqrt 2*v1 i ∧ v2 i-v0 i=Real.sqrt 2*v3 i := by
  have hs : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  let R : ι → ℝ := fun i => (v0 i+v2 i-Real.sqrt 2*v1 i)^2 +
            (v2 i-v0 i-Real.sqrt 2*v3 i)^2
  have hR : ∑ i, R i = 0 := by
    dsimp only [R]
    rw [face_sos v0 v1 v2 v3 h0 h1 h2 h3, he]
    nlinarith
  intro i
  have hr (j : ι) : 0 ≤ R j := by
    dsimp [R]
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hi : R i ≤ ∑ j, R j :=
    Finset.single_le_sum (fun j _ => hr j) (Finset.mem_univ i)
  rw [hR] at hi
  dsimp only [R] at hi
  constructor <;> nlinarith [sq_nonneg (v0 i+v2 i-Real.sqrt 2*v1 i), sq_nonneg (v2 i-v0 i-Real.sqrt 2*v3 i)]

/-- Incidence lower bound with bad residual boxes and bounded price. -/
theorem center_budget (N M D Bf Bn H p lam : ℝ)
    (_hM : 0≤M) (hp : 0≤p) (hlam : 0≤lam) (hf : 0≤Bf)
    (hpM : p*M≤2)
    (hcount : N≤M*D+M*Bf+2*Bn)
    (henergy : lam*(Bf+p*Bn)≤H) :
    lam*p/2*(N-M*D)≤H := by
  have h1 : p*(N-M*D) ≤ p*(M*Bf+2*Bn) :=
    mul_le_mul_of_nonneg_left (by linarith) hp
  have h2 : p*M*Bf≤2*Bf := mul_le_mul_of_nonneg_right hpM hf
  have h3 : p*(N-M*D)≤2*(Bf+p*Bn) := by nlinarith
  have h4 : lam*(p*(N-M*D))≤lam*(2*(Bf+p*Bn)) :=
    mul_le_mul_of_nonneg_left h3 hlam
  nlinarith

/-- Scalar price gap if the counted noncentral density is below g/(4M). -/
theorem gap_reserve (N p g x : ℝ) (hN : 0≤N) (hp : 0≤p)
    (_hg : 0≤g) (hg' : g≤1) (hx : x≤g*N/4) :
    p*(1-g/4)*(N-x) ≥ p*(1-g/2)*N := by
  have hc : 0≤1-g/4 := by linarith
  have h1 : (1-g/4)* (N-g*N/4) ≤ (1-g/4)*(N-x) :=
    mul_le_mul_of_nonneg_left (by linarith) hc
  have h2 : (1-g/2)*N≤(1-g/4)*(N-g*N/4) := by
    have hh := mul_nonneg (sq_nonneg g) hN
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left (h2.trans h1) hp]

/-- Late-coupling suppression exponent reserve. -/
theorem tail_paid (N beta e cost : ℝ) (hN : 0≤N)
    (h : cost≤beta*e/4) :
    N*(-beta*e/2+cost)≤-beta*e*N/4 := by
  nlinarith [mul_le_mul_of_nonneg_left h hN]

/-- Pay the actual local comparator error via the square of sqrt W−a. -/
theorem curvature_square_payment (w a : ℝ) (hw : 0≤w) :
    w-a*Real.sqrt w ≥ w/2-a^2/2 := by
  have hs : (Real.sqrt w)^2=w := Real.sq_sqrt hw
  nlinarith [sq_nonneg (Real.sqrt w-a)]

/-- Excess-energy budget after the square payment. -/
theorem curvature_deficit_budget (H trial W p D T A N : ℝ)
    (hl : trial+W/2+p*D/2+p*T-A^2*p^2*N/2≤H)
    (hu : H≤trial+p^2*N) :
    W+p*D+2*p*T≤(A^2+2)*p^2*N := by
  nlinarith

#print axioms face_cauchy
#print axioms face_cauchy_equal
#print axioms face_sos_point
#print axioms face_sos
#print axioms frustrated_face_bound
#print axioms frustrated_face_equal
#print axioms center_budget
#print axioms gap_reserve
#print axioms tail_paid
#print axioms curvature_square_payment
#print axioms curvature_deficit_budget

end CentralFrustration
