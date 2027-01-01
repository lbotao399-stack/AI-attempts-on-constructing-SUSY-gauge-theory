import B7ActualOldOriginalPlusColorInvariant432

/-! The literal original plusRaw at an A site or a P cover site.
Both reduce to the same local polynomial on their own true physical sites;
the P deck rotation disappears only through its actual color contraction. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open LatticeGap LatticeGap.Xi XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

def plusCoeff (α β:Fin 4):ℂ :=
    (chargeSpin*((1/2:ℂ) • (1+gradingSpin))) α β

def plusScale (a:ℝ):ℂ := ((a ^ (-(3:ℝ)/2) : ℝ):ℂ)

def plusSite (a:ℝ)(x:Site n):Obs n :=
  ((1/2:ℂ)*(plusScale a)^2) • ∑α:Fin 4,∑β:Fin 4,plusCoeff α β •
    ∑b:Fin 3,(FreeAlgebra.ι ℂ (x,α,b):Obs n)*FreeAlgebra.ι ℂ (x,β,b)

theorem row_one (i:Slot n):LatticeGap.row ((1:Op n) i)=FreeAlgebra.ι ℂ i:=by
  have h:((1:Op n) i)=(fun j=>if j=i then (1:ℂ) else 0):=by
    funext j
    simp [Matrix.one_apply,eq_comm]
  rw [h,row_basis]

theorem actual_A_plusRaw_site (a:ℝ)(U:Config n)(x:Site n):
    LatticeGap.polyAt a U x plusRaw=plusSite a x:=by
  classical
  simp only [plusRaw,LatticeGap.polyAt,map_smul,map_sum,map_mul,FreeAlgebra.lift_ι_apply,
    Letter.weight,List.length_nil,Nat.mul_zero,Nat.add_zero,factorAt,spinDiffs,List.foldr_nil,row_one]
  simp only [plusSite,plusScale,plusCoeff,pow_two,smul_mul_assoc,mul_smul_comm,smul_smul,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro α hα
  apply Finset.sum_congr rfl
  intro β hβ
  apply Finset.sum_congr rfl
  intro c hc
  congr 1
  ring

theorem actual_plusSite_obsGauge (a:ℝ)(g:Site n→SU2)(x:Site n):
    obsGauge g (plusSite a x)=plusSite a x:=by
  unfold plusSite
  simp only [map_smul,map_sum,map_mul,obsGauge_ι,actual_colorBilinear_invariant]

theorem actual_P_plusRaw_site (a:ℝ)(U:Config n)(y:Site (2*n)):
    Magnetic.polyAt a U y plusRaw=plusSite a (Magnetic.fold y):=by
  classical
  simp only [plusRaw,Magnetic.polyAt,AlgHom.comp_apply,map_smul,map_sum,map_mul,FreeAlgebra.lift_ι_apply,
    Letter.weight,List.length_nil,Nat.mul_zero,Nat.add_zero,Magnetic.coverFactor,
    Magnetic.coverDiffs,List.foldr_nil,row_one,Magnetic.down]
  change (1/2:ℂ) • (∑α:Fin 4,∑β:Fin 4,∑c:Fin 3,plusCoeff α β •
    ((plusScale a • colorRow (Magnetic.fold y) α (Magnetic.twist y) c)*
      (plusScale a • colorRow (Magnetic.fold y) β (Magnetic.twist y) c)))=plusSite a (Magnetic.fold y)
  calc
    _ = ∑α:Fin 4,∑β:Fin 4,((1/2:ℂ)*(plusScale a)^2*plusCoeff α β) •
      (∑c:Fin 3,colorRow (Magnetic.fold y) α (Magnetic.twist y) c*
        colorRow (Magnetic.fold y) β (Magnetic.twist y) c) := by
      simp only [Finset.smul_sum,smul_mul_assoc,mul_smul_comm,smul_smul,pow_two]
      apply Finset.sum_congr rfl
      intro α hα
      apply Finset.sum_congr rfl
      intro β hβ
      apply Finset.sum_congr rfl
      intro c hc
      congr 1
      ring
    _ = _ := by
      simp only [actual_colorBilinear_invariant,plusSite,Finset.smul_sum,smul_smul]

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_A_plusRaw_site
#print axioms B7ActualOldOriginalObsGauge.actual_plusSite_obsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_P_plusRaw_site
