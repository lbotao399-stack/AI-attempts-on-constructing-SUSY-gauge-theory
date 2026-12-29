import Mathlib

/-! Actual original four-color insertion law Eq(118.3).
One unobserved cyclic color opens the normalized path,
one unobserved open color separates normalized left/right paths.
Do not replace insertion law with uniform proper coloring.
The two original deletion identities are the input. -/
namespace XuGap
open scoped BigOperators
noncomputable section
variable {X Y:Type*} [Fintype X] [Fintype Y]

def originalColorOpenZ944 {X:Type*} [Fintype X] (B:X→ℝ):ℝ:=∑ x,B x

def originalColorGapZ944 (B:X→Fin 4→Y→ℝ):ℝ:=
  ∑ x,∑ y,∑ b,B x b y

theorem originalColorGapTotal944 (Bx:X→ℝ) (By:Y→ℝ)
    (B:X→Fin 4→Y→ℝ) (c:ℝ)
    (h:∀ x y,∑ b,B x b y=c*Bx x*By y):
    originalColorGapZ944 B=c*originalColorOpenZ944 Bx*originalColorOpenZ944 By := by
  unfold originalColorGapZ944 originalColorOpenZ944
  simp_rw [h]
  calc
    _=∑ x,c*Bx x*(∑ y,By y):=by simp_rw [Finset.mul_sum]
    _=(∑ x,c*Bx x)*(∑ y,By y):=by rw [Finset.sum_mul]
    _=_:=by rw [Finset.mul_sum Finset.univ Bx c]

theorem originalColorGapNormalized944 (Bx:X→ℝ) (By:Y→ℝ)
    (B:X→Fin 4→Y→ℝ) (c:ℝ)
    (hc:0<c) (hx:0<originalColorOpenZ944 Bx) (hy:0<originalColorOpenZ944 By)
    (h:∀ x y,∑ b,B x b y=c*Bx x*By y) (x:X) (y:Y) :
    (∑ b,B x b y/originalColorGapZ944 B)=
      (Bx x/originalColorOpenZ944 Bx)*(By y/originalColorOpenZ944 By) := by
  rw [←Finset.sum_div,h,originalColorGapTotal944 Bx By B c h]
  field_simp [hc.ne',hx.ne',hy.ne'];ring

def originalColorCycleZ944 (B:Fin 4→X→ℝ):ℝ:=∑ x,∑ b,B b x

theorem originalColorCycleTotal944 (B:Fin 4→X→ℝ) (Bo:X→ℝ)
    (h:∀ x,∑ b,B b x=6*Bo x) :
    originalColorCycleZ944 B = 6*originalColorOpenZ944 Bo := by
  unfold originalColorCycleZ944 originalColorOpenZ944
  simp_rw [h,←Finset.mul_sum]

theorem originalColorCycleNormalized944 (B:Fin 4→X→ℝ) (Bo:X→ℝ)
    (h:∀ x,∑ b,B b x=6*Bo x) (hp:0<originalColorOpenZ944 Bo) (x:X) :
    (∑ b,B b x/originalColorCycleZ944 B)=Bo x/originalColorOpenZ944 Bo := by
  rw [←Finset.sum_div,h,originalColorCycleTotal944 B Bo h]
  field_simp [hp.ne'];ring

/-- Summing actual empty-right open deletion gives Z(n+1)=(4+2n)Z(n).
The explicit scalar normalization is 2^n (n+1)!. -/
theorem originalColorOpenNormalizer944 (Z:ℕ→ℝ) (h0:Z 0=1)
    (hstep:∀ n,Z (n+1)=(4+2*(n:ℝ))*Z n) :
    ∀ n,Z n=(2:ℝ)^n*((n+1).factorial:ℝ) := by
  intro n
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [hstep,ih,pow_succ]
    have e: (n+1+1).factorial=(n+1+1)*(n+1).factorial:=Nat.factorial_succ (n+1)
    rw [e,Nat.cast_mul]
    push_cast
    ring

#print axioms originalColorGapTotal944
#print axioms originalColorGapNormalized944
#print axioms originalColorCycleTotal944
#print axioms originalColorCycleNormalized944
#print axioms originalColorOpenNormalizer944
end
end XuGap
