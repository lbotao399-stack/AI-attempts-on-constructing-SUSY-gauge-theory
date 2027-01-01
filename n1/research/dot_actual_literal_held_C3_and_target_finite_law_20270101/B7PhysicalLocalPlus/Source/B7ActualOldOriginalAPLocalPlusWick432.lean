import B7ActualOldOriginalAPLocalWick432

/-! Local chiral density on the literal gauge-invariant original plusSite,
normalized by its own finite Berezin vacuum. Same common-support bound at
positive common mass, including actual scaling factor. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2VacuumSign Recon.Flux
open LatticeGap LatticeDag.Exchange
open scoped Matrix BigOperators Matrix.Norms.L2Operator
variable {n:ℕ}[NeZero n]

theorem actual_A_berezin_two_basis (U:Config n)(m:ℝ)(i j:Slot n):
    berezin U m (FreeAlgebra.ι ℂ j*FreeAlgebra.ι ℂ i)=fieldWord U m 2 ![basisField j,basisField i]:=by
  have he:mon [j,i]=(FreeAlgebra.ι ℂ j*FreeAlgebra.ι ℂ i:Obs n):=by simp [mon]
  rw [←he]
  rw [berezin_mon]
  congr 1
  funext k x
  fin_cases k <;> rfl

theorem actual_P_berezin_two_basis (U:Config n)(m:ℝ)(i j:Slot n):
    Magnetic.berezin U m (FreeAlgebra.ι ℂ j*FreeAlgebra.ι ℂ i)=Magnetic.fieldWord U m 2 ![basisField j,basisField i]:=by
  have he:mon [j,i]=(FreeAlgebra.ι ℂ j*FreeAlgebra.ι ℂ i:Obs n):=by simp [mon]
  rw [←he,magnetic_eq]
  rw [berezinOf_mon]
  unfold Magnetic.fieldWord
  congr 1
  funext k x
  fin_cases k <;> rfl

def plusCoeffBudget:ℝ:=∑α:Fin 4,∑β:Fin 4,∑b:Fin 3,‖plusCoeff α β‖

theorem actual_AP_local_plus_site (g0:Geometry)(β m a:ℝ)(U:Config g0.n)(R K:ℕ)(x:Site g0.n)
    (hA:gaugeDensity β U≠0)(hP:Magnetic.gaugeDensity β U≠0)(hm:0<m)(hm1:m≤1)
    (h:SafeCone ((2*R)*K) x):
    ‖berezin U m (plusSite a x)/vacuum U m-
      Magnetic.berezin U m (plusSite a x)/Magnetic.berezin U m 1‖≤
      ‖(1/2:ℂ)*(plusScale a)^2‖*plusCoeffBudget*
        (2*((1-m)^K/m)+4*((K:ℝ)^2*complementError R)):=by
  simp only [plusSite,map_smul,map_sum,smul_eq_mul,actual_A_berezin_two_basis,actual_P_berezin_two_basis,
    mul_div_assoc,Finset.sum_div,←mul_sub,norm_mul]
  simp only [←Finset.sum_sub_distrib,←mul_sub]
  have ht:‖∑α:Fin 4,∑β:Fin 4,plusCoeff α β *
      ∑b:Fin 3,(fieldWord U m 2 ![basisField (x,α,b),basisField (x,β,b)]/vacuum U m-
        Magnetic.fieldWord U m 2 ![basisField (x,α,b),basisField (x,β,b)]/Magnetic.berezin U m 1)‖≤
      plusCoeffBudget*(2*((1-m)^K/m)+4*((K:ℝ)^2*complementError R)):=by
    unfold plusCoeffBudget
    simp only [Finset.sum_mul]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro α hα
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro σ hσ
    rw [norm_mul]
    simp only [←Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro b hb
    exact actual_AP_local_two_word g0 β m U R K (x,σ,b) (x,α,b) hA hP hm hm1 h
  simp only [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (norm_nonneg ((plusScale a)^2))) (norm_nonneg (1/2:ℂ))
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_AP_local_plus_site
