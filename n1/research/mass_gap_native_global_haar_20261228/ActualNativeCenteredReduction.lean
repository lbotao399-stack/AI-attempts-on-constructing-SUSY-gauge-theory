import XuGap.ActualNativePuncturedPeriodic
namespace XuGap.ActualNativeCenteredReduction
noncomputable section
open Complex
open scoped BigOperators
open XuGap.ActualNativePuncturedPeriodic

def centerIndex (x:ℝ):ℤ:=⌊(x+Real.pi)/(2*Real.pi)⌋
def centerReal (x:ℝ):ℝ:=x-2*Real.pi*(centerIndex x:ℝ)

theorem centered_abs (x:ℝ):|centerReal x|≤Real.pi:=by
  have hp:0<2*Real.pi:=by positivity
  have hl:=Int.floor_le ((x+Real.pi)/(2*Real.pi))
  have hu:=Int.lt_floor_add_one ((x+Real.pi)/(2*Real.pi))
  have h1:2*Real.pi*(centerIndex x:ℝ)≤x+Real.pi:=by
    have h: (centerIndex x:ℝ)≤(x+Real.pi)/(2*Real.pi):=hl
    simpa [mul_comm] using (le_div_iff₀ hp).mp h
  have h2:x+Real.pi<2*Real.pi*((centerIndex x:ℝ)+1):=by
    have h:(x+Real.pi)/(2*Real.pi)<(centerIndex x:ℝ)+1:=hu
    simpa [mul_comm] using (div_lt_iff₀ hp).mp h
  rw [abs_le]
  unfold centerReal
  constructor <;> linarith

theorem centered_periodic (x:ℝ) (n:ℤ):centerReal (x+2*Real.pi*(n:ℝ))=centerReal x:=by
  unfold centerReal centerIndex
  have h:(x+2*Real.pi*(n:ℝ)+Real.pi)/(2*Real.pi)=
      (x+Real.pi)/(2*Real.pi)+(n:ℝ):=by
    field_simp [Real.pi_ne_zero]
    ring
  rw [h,Int.floor_add_intCast]
  push_cast
  ring

def centerComplex (z:ℂ):ℂ:=z-(centerIndex z.re:ℂ)*(2*(Real.pi:ℂ))

theorem centerComplex_re (z:ℂ):(centerComplex z).re=centerReal z.re:=by
  simp [centerComplex,centerReal,Complex.mul_re]; ring

theorem centerComplex_im (z:ℂ):(centerComplex z).im=z.im:=by
  simp [centerComplex,Complex.mul_im]

theorem centered_complex_shift_invariant (k:ℕ) (i j:Fin 4) (p:Fin 4→ℂ):
    fullGraph k (Function.update p j (centerComplex (p j))) i=fullGraph k p i:=by
  unfold centerComplex
  have h:=fullGraph_int_shift k i j p (-(centerIndex (p j).re))
  push_cast at h
  simpa [sub_eq_add_neg,neg_mul] using h

/-- Literal reduction of all real coordinates using the exact integer
periodic graph, preserving imaginary parts of the actual complex point. -/
theorem centered_complex_fullGraph (k:ℕ) (p:Fin 4→ℂ) (i:Fin 4):
    fullGraph k (fun j=>centerComplex (p j)) i=fullGraph k p i:=by
  let q(n:ℕ):Fin 4→ℂ:=fun j=>if j.val<n then centerComplex (p j) else p j
  have hstep(j:Fin 4):Function.update (q j.val) j (centerComplex (q j.val j))=q (j.val+1):=by
    funext l
    by_cases hl:l=j
    · subst l; simp [q]
    · rw [Function.update_of_ne hl]
      unfold q
      have he:l.val<j.val ↔ l.val<j.val+1:=by
        have hn:l.val≠j.val:=fun h=>hl (Fin.ext h)
        omega
      simp [he]
  have h(n:ℕ) (hn:n≤4):fullGraph k (q n) i=fullGraph k p i:=by
    induction n with
    | zero=>simp [q]
    | succ n ih=>
      let j:Fin 4:=⟨n,by omega⟩
      have hh:=centered_complex_shift_invariant k i j (q n)
      rw [show Function.update (q n) j (centerComplex (q n j))=q (n+1) from hstep j] at hh
      exact hh.trans (ih (by omega))
  have hq:q 4=(fun j=>centerComplex (p j)):=by funext j; simp [q,j.isLt]
  rw [←hq]
  exact h 4 le_rfl

theorem centered_near_lower (x y d:ℝ) (hx:|x|≤Real.pi)
    (_hd:0≤d) (hdp:d≤Real.pi/4) (hy:|y-x|≤d):
    |x|-d≤|centerReal y|:=by
  have hp:0<2*Real.pi:=by positivity
  have hxa:=abs_le.mp hx
  have hya:=abs_le.mp hy
  let n:=centerIndex y
  have hn0:(n:ℝ)≤(y+Real.pi)/(2*Real.pi):=Int.floor_le _
  have hn1:(y+Real.pi)/(2*Real.pi)<(n:ℝ)+1:=Int.lt_floor_add_one _
  have hnlo:(-1:ℤ)≤n:=by
    by_contra! h
    have hh:(n:ℝ)≤-2:=by exact_mod_cast (show n≤-2 by omega)
    have h1: y+Real.pi<((n:ℝ)+1)*(2*Real.pi):=(div_lt_iff₀ hp).mp hn1
    nlinarith [mul_le_mul_of_nonneg_right hh hp.le,Real.pi_pos]
  have hnhi:n≤1:=by
    by_contra! h
    have hh:(2:ℝ)≤n:=by exact_mod_cast (show 2≤n by omega)
    have h1:(n:ℝ)*(2*Real.pi)≤y+Real.pi:=(le_div_iff₀ hp).mp hn0
    nlinarith [mul_le_mul_of_nonneg_right hh hp.le,Real.pi_pos]
  have hcases:n=-1∨n=0∨n=1:=by omega
  change |x|-d≤|y-2*Real.pi*(n:ℝ)|
  rcases hcases with hn|hn|hn
  · rw [hn,Int.cast_neg,Int.cast_one]
    have h1:Real.pi-d≤y+2*Real.pi:=by linarith
    have he:y-2*Real.pi*(-1)=y+2*Real.pi:=by ring
    rw [he]
    exact (sub_le_sub_right hx d).trans (h1.trans (le_abs_self _))
  · rw [hn,Int.cast_zero,mul_zero,sub_zero]
    have h:=abs_sub_abs_le_abs_sub x y
    rw [abs_sub_comm] at h
    linarith
  · rw [hn,Int.cast_one,mul_one]
    have h1:Real.pi-d≤-(y-2*Real.pi):=by linarith
    exact (sub_le_sub_right hx d).trans (h1.trans (neg_le_abs _))

#print axioms XuGap.ActualNativeCenteredReduction.centered_abs
#print axioms XuGap.ActualNativeCenteredReduction.centered_periodic
#print axioms XuGap.ActualNativeCenteredReduction.centerComplex_re
#print axioms XuGap.ActualNativeCenteredReduction.centerComplex_im
#print axioms XuGap.ActualNativeCenteredReduction.centered_complex_shift_invariant
#print axioms XuGap.ActualNativeCenteredReduction.centered_complex_fullGraph
#print axioms XuGap.ActualNativeCenteredReduction.centered_near_lower
end
end XuGap.ActualNativeCenteredReduction
