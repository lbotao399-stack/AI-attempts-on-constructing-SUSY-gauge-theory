import Mathlib

/-! Original (121.4), with adjoint-Majorana SU2 group factor.
The fermion contribution is controlled once per whole interval,
not its absolute step errors. -/
noncomputable section
namespace XuGap.ActualU03ReferenceCenters948
open scoped BigOperators

theorem exact_group_ratio (L:ℝ) (hL:0<Real.log L):
    let ell:=11/(3*Real.pi^2)*Real.log L
    let ellF:=2/(3*Real.pi^2)*Real.log L
    ellF/ell=2/11 ∧ ell-ellF=3/(Real.pi^2)*Real.log L ∧ 0<ell := by
  dsimp
  have hp:=Real.pi_ne_zero
  constructor
  · field_simp; ring
  constructor
  · ring
  · positivity

theorem centers_bounds (x ell ellF d Z:ℝ) (hx:0<x) (hel:0≤ell) (_hd:0≤d) (_hZ:0≤Z)
    (hclear1 : 3*ell/4≤ell-ellF-d) (hclear2 : ell-ellF+d≤5*ell/4) (hxZ:x≥8*Z)
    (ug uf:ℕ→ℝ) (hg:∀ j,|ug j+ell|≤d)
    (hf:∀ s,|∑ j∈Finset.range s,uf j-(s:ℝ)*ellF|≤Z) :
    ∀ s:ℕ, 3*(x+s*ell)/4≤x-∑ j∈Finset.range s,(ug j+uf j) ∧
      x-∑ j∈Finset.range s,(ug j+uf j)≤3*(x+s*ell)/2 := by
  intro s
  have hgg : |∑ j∈Finset.range s,ug j+(s:ℝ)*ell|≤(s:ℝ)*d := by
    have e:(∑ j∈Finset.range s,(ug j+ell))=(∑ j∈Finset.range s,ug j)+(s:ℝ)*ell:=by simp [Finset.sum_add_distrib,nsmul_eq_mul]
    rw [←e]
    calc
      _≤∑ j∈Finset.range s,|ug j+ell|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑ j∈Finset.range s,d:=Finset.sum_le_sum (fun j _=>hg j)
      _=_:=by simp [nsmul_eq_mul]
  have h1:=abs_le.mp hgg
  have h2:=abs_le.mp (hf s)
  rw [Finset.sum_add_distrib]
  constructor
  · nlinarith only [h1.2,h2.2,hxZ,hx,mul_le_mul_of_nonneg_left hclear1 (Nat.cast_nonneg s)]
  · nlinarith only [h1.1,h2.1,hxZ,hx,hel,mul_le_mul_of_nonneg_left hclear2 (Nat.cast_nonneg s)]

end XuGap.ActualU03ReferenceCenters948
end
#print axioms XuGap.ActualU03ReferenceCenters948.exact_group_ratio
#print axioms XuGap.ActualU03ReferenceCenters948.centers_bounds
