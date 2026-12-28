import XuGap.NativeActualSmoothBand947
namespace XuGap.NativeSmoothBandDirichlet947
noncomputable section
open scoped BigOperators
open Real Finset XuGap.NativeSmoothBandAlias947

/-- Odd-width averaging sinc is exactly a finite Dirichlet polynomial
on the native centered chart. In particular its removable zero is a
true smooth polynomial value, not an assumed l'Hôpital limit. -/
def dirichletBox (k:ℕ) (q:ℝ):ℝ:=
  (1+2*(∑ j∈Finset.range k,Real.cos (((j:ℝ)+1)*q)))/((2*k+1:ℕ):ℝ)

theorem dirichlet_telescoping (k:ℕ) (q:ℝ) :
    Real.sin (q/2)*(1+2*(∑ j∈Finset.range k,Real.cos (((j:ℝ)+1)*q)))=
      Real.sin (((2*k+1:ℕ):ℝ)*q/2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have he : Real.sin (q/2)*2*Real.cos (((k:ℝ)+1)*q)=
        Real.sin (((2*(k+1)+1:ℕ):ℝ)*q/2)-Real.sin (((2*k+1:ℕ):ℝ)*q/2):=by
      have h1:=Real.sin_add (((k:ℝ)+1)*q) (q/2)
      have h2:=Real.sin_sub (((k:ℝ)+1)*q) (q/2)
      have h3 : ((k:ℝ)+1)*q+q/2=((2*(k+1)+1:ℕ):ℝ)*q/2:=by push_cast; ring
      have h4 : ((k:ℝ)+1)*q-q/2=((2*k+1:ℕ):ℝ)*q/2:=by push_cast; ring
      rw [h3] at h1
      rw [h4] at h2
      linarith only [h1,h2]
    linarith only [ih,he]

theorem dirichletBox_eq (k:ℕ) (q:ℝ) (hq:|q|≤Real.pi) :
    dirichletBox k q=boxFactor (2*k+1) q:=by
  by_cases hz:q=0
  · subst q
    unfold dirichletBox boxFactor
    simp
    field_simp
    ring
  · have hsin:Real.sin (q/2)≠0:=by
      have h:=half_sin_lower q hq
      have hh : 0 < |q| / Real.pi :=div_pos (abs_pos.mpr hz) Real.pi_pos
      exact abs_pos.mp (hh.trans_le h)
    have hN:((2*k+1:ℕ):ℝ)≠0:=by positivity
    unfold dirichletBox boxFactor
    rw [if_neg hz]
    apply (div_eq_div_iff hN (mul_ne_zero hN hsin)).mpr
    have hh:=dirichlet_telescoping k q
    rw [←hh]
    ring

theorem dirichletBox_contDiff (k:ℕ) (n:ℕ∞) : ContDiff ℝ n (dirichletBox k):=by
  have hh (j:ℕ):ContDiff ℝ n (fun q:ℝ=>Real.cos (((j:ℝ)+1)*q)):=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hsum (s:Finset ℕ):ContDiff ℝ n (fun q:ℝ=>∑ j∈s,Real.cos (((j:ℝ)+1)*q)):=by
    induction s using Finset.induction_on with
    | empty=>simp; exact contDiff_const
    | @insert j s hj hs =>simpa only [Finset.sum_insert hj] using (hh j).add hs
  unfold dirichletBox
  exact (contDiff_const.add (contDiff_const.mul (hsum (Finset.range k)))).div_const _

theorem dirichletBox_zero (k:ℕ) : dirichletBox k 0=1:=by
  rw [dirichletBox_eq k 0 (by simp [Real.pi_pos.le])]
  simp [boxFactor]

end
end XuGap.NativeSmoothBandDirichlet947
#print axioms XuGap.NativeSmoothBandDirichlet947.dirichlet_telescoping
#print axioms XuGap.NativeSmoothBandDirichlet947.dirichletBox_eq
#print axioms XuGap.NativeSmoothBandDirichlet947.dirichletBox_contDiff
#print axioms XuGap.NativeSmoothBandDirichlet947.dirichletBox_zero
