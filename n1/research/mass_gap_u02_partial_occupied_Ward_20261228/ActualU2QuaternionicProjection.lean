import XuGap.ActualU2SectorProjection
namespace XuGap.ActualU2QuaternionicProjection
noncomputable section
open scoped Matrix BigOperators
open ActualFiniteSU2OverlapU01 ActualU2SectorProjection ActualU2SpinReality ActualU2JDet ActualU2GWAlgebra ActualU2AdmittedSkew ActualU2VacuumSign
variable {n:ℕ} [NeZero n]
theorem actual_polarity_quaternionic (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0) :
    polarity (wilsonH U)*J=J*((polarity (wilsonH U)).map star) := by
  let S:=polarity (wilsonH U)
  have hs : (S.map star)*J=J*S := by
    rw [map_star_transpose,actual_polarity_star β U h]
    exact actual_polarity_J_bilinear β U h
  have hh:=congrArg (fun A:Op n=>A.map (starRingEnd ℂ)) hs
  simp only [Matrix.map_mul] at hh
  change ((S.map star).map star)*(J.map star)=(J.map star)*(S.map star) at hh
  rw [J_real] at hh
  have he : (S.map star).map star=S := by ext i j; exact star_star _
  rw [he] at hh
  exact hh
theorem actual_occupied_quaternionic (β:ℝ) (U:Config n) (h:gaugeDensity β U≠0) :
    occupied U*J=J*((occupied U).map star) := by
  have he : (occupied U).map star=(1/2:ℂ) • (1+(polarity (wilsonH U)).map star) := by
    ext i j
    change star ((1/2:ℂ)*((1:Op n) i j+polarity (wilsonH U) i j))=(1/2:ℂ)*((1:Op n) i j+star (polarity (wilsonH U) i j))
    rw [star_mul,star_add,show star (1/2:ℂ)=1/2 by norm_num]
    have h1:star ((1:Op n) i j)=(1:Op n) i j := by simp [Matrix.one_apply]
    rw [h1]
    ring
  rw [he,occupied,smul_mul_assoc,mul_smul_comm,add_mul,mul_add,one_mul,mul_one,actual_polarity_quaternionic β U h]
theorem actual_chirPlus_quaternionic : (chirPlus:Op n)*J=J*((chirPlus:Op n).map star) := by
  have he : ((chirPlus:Op n).map star)=(1/2:ℂ) • (1+((chir:Op n).map star)) := by
    ext i j
    change star ((1/2:ℂ)*((1:Op n) i j+chir i j))=(1/2:ℂ)*((1:Op n) i j+star (chir i j))
    rw [star_mul,star_add,show star (1/2:ℂ)=1/2 by norm_num]
    have h1:star ((1:Op n) i j)=(1:Op n) i j := by simp [Matrix.one_apply]
    rw [h1]
    ring
  rw [he,chirPlus,smul_mul_assoc,mul_smul_comm,add_mul,mul_add,one_mul,mul_one,chir_real,chir_J_commute]
#print axioms actual_polarity_quaternionic
#print axioms actual_occupied_quaternionic
#print axioms actual_chirPlus_quaternionic
end
end XuGap.ActualU2QuaternionicProjection
