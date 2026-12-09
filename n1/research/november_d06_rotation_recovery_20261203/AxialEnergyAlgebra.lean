import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite identities only; no Wilson transfer, spectrum, or continuum-limit theorem. -/
namespace D06R95Axial
def den (v c : ℝ) := 1-2*v*c+v^2
def num (v c : ℝ) (n : ℕ) := (1+v^(n+1))*c-v-v^n

theorem ratioCross (v c d : ℝ) (n : ℕ) :
    num v d n*den v c-num v c n*den v d =
    (d-c)*(1-v^2)*(1-v^(n+1)) := by unfold num den; rw [pow_succ]; ring

theorem denPositive {v c : ℝ} (hv : 0≤v) (h : v<1) (hc : c≤1) : 0<den v c := by
  have h1 : 0 < (1-v)^2 := sq_pos_of_pos (by linarith)
  have h2 : 0≤2*v*(1-c) := by positivity
  unfold den
  linarith

theorem ratioMonotone {v c d : ℝ} (n : ℕ) (hv : 0≤v) (h : v<1)
    (hcd : c≤d) (hd : d≤1) : num v c n/den v c ≤ num v d n/den v d := by
  apply (div_le_div_iff₀ (denPositive hv h (le_trans hcd hd)) (denPositive hv h hd)).2
  have h1 : 0≤1-v^2 := sub_nonneg.mpr (pow_le_one₀ hv h.le)
  have h2 : 0≤1-v^(n+1) := sub_nonneg.mpr (pow_le_one₀ hv h.le)
  have hp : 0≤(d-c)*(1-v^2)*(1-v^(n+1)) := by positivity
  linarith only [ratioCross v c d n,hp]

def geom {R : Type*} [CommRing R] (v : R) : ℕ → R
  | 0 => 0
  | n+1 => geom v n+v^n

theorem geometricSum {R : Type*} [CommRing R] (v : R) (n : ℕ) :
    (1-v)*geom v n=1-v^n := by
  induction n with
  | zero => simp [geom]
  | succ n ih => simp only [geom,mul_add,ih,pow_succ];ring

theorem nontrivialRoot {K : Type*} [Field K] (z : K) (n : ℕ)
    (h1 : z≠1) (hN : z^n=1) : geom z n-1 = -1 := by
  have hz : 1-z≠0 := sub_ne_zero.mpr (Ne.symm h1)
  have hh := geometricSum z n
  rw [hN,sub_self,mul_eq_zero] at hh
  rw [hh.resolve_left hz]; ring

theorem unitRoot {R : Type*} [CommRing R] (n : ℕ) : geom (1:R) n = n := by
  induction n with
  | zero => simp [geom]
  | succ n ih => simp [geom,ih]

theorem autocorrelation (s t q : ℝ) (hs : 0<s) (heq : q=2*s-2*t) :
    1-t/s=q/(2*s) := by field_simp; linarith

theorem abelAdd {R : Type*} [CommRing R] (w v c s : R) :
    w*(s+c)-v*s = (w-v)*s+w*c := by ring

theorem exponentAudit :
  (1/8:ℚ)-4*(1/48)=1/24 ∧ 2*(1/48:ℚ)=1/24 ∧
  (1/4:ℚ)/2=1/8 ∧ (1/2:ℚ)-3/2*(1/4)=1/8 ∧
  (1/8:ℚ)/8=1/64 := by norm_num

#print axioms ratioCross
#print axioms denPositive
#print axioms ratioMonotone
#print axioms geometricSum
#print axioms nontrivialRoot
#print axioms unitRoot
#print axioms autocorrelation
#print axioms abelAdd
#print axioms exponentAudit
end D06R95Axial
