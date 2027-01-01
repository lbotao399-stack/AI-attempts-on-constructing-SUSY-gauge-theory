import B7ActualOldOriginalAFixedGaugeLaw432

/-! Raw support mismatch is not a rare collar fluctuation: ordinary
A gauge motion at one site reverses the fundamental magnetic seam face.
The two P-admitted sets are disjoint along a measure-preserving A symmetry. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap LatticeDag.Periodic B7ActualOldOriginalP MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

theorem omega1_conj_omega0_neg:
    fundamental (Magnetic.omega1⁻¹*Magnetic.omega0*Magnetic.omega1)= -fundamental Magnetic.omega0:=by
  simp only [fund_mul,fund_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Magnetic.omega0,Magnetic.omega1,fundamental,XuGap.ActualSU2HaarU01.mat,colorBasis,Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,Fin.sum_univ_two,Complex.I_sq]

theorem magnetic_inner_sign (a b c:SU2):
    fundamental (a*Magnetic.omega1⁻¹*Magnetic.omega0*(Magnetic.omega1*b)*c)=
    -fundamental (a*Magnetic.omega0*b*c):=by
  rw [show a*Magnetic.omega1⁻¹*Magnetic.omega0*(Magnetic.omega1*b)*c=
    a*(Magnetic.omega1⁻¹*Magnetic.omega0*Magnetic.omega1)*b*c by group]
  rw [fund_mul,fund_mul,fund_mul,omega1_conj_omega0_neg]
  simp only [fund_mul,mul_neg,neg_mul]

theorem specialGauge_magnetic_flip (g:Geometry)(U:Config g.n):
    plaquette (Magnetic.lift (rawGaugeMove (specialGauge g) U)) (Magnetic.embed (badCorner g)) 0 2=
      -plaquette (Magnetic.lift U) (Magnetic.embed (badCorner g)) 0 2:=by
  rw [actual_embedded_plaquette_eq _ _ _ _ (by decide : (0:Fin 4)≠2),actual_embedded_plaquette_eq U _ _ _ (by decide : (0:Fin 4)≠2)]
  simp only [embeddedSeamSign,show (2:Fin 4)≠1 by decide,show (0:Fin 4)≠1 by decide,and_false,false_and,or_false,if_false,one_smul]
  rcases badCorner_gauge_values g with ⟨ha,hb,hc,hd⟩
  rcases badCorner_steps g with ⟨hs0,hs1,hs2,hs3⟩
  have hcomm:advance (advance (badCorner g) 2) 0=advance (advance (badCorner g) 0) 2:=by simp [advance]
  unfold physicalPlaquette
  simp only [seamLink_eq,rawGaugeMove,ha,hb,hc,hd,hcomm,hs0,hs1,hs2,hs3,mul_one,one_mul,inv_one]
  exact magnetic_inner_sign _ _ _

theorem actual_opposite_P_admission_disjoint (g:Geometry)(β:ℝ)(U:Config g.n):
    Magnetic.gaugeDensity β U≠0→Magnetic.gaugeDensity β (rawGaugeMove (specialGauge g) U)=0:=by
  intro hA
  by_contra hB
  let V:=rawGaugeMove (specialGauge g) U
  let x:=badCorner g
  have ha:=actual_P_nonzero_ne_allFaces β U hA (x,0,2)
  have hb:=actual_P_nonzero_ne_allFaces β V hB (x,0,2)
  unfold Pface at ha hb
  rw [if_pos (by decide : (0:Fin 4)<2)] at ha hb
  unfold plaquetteWeight at ha hb
  have hca:=right_ne_zero_of_mul ha
  have hcb:=right_ne_zero_of_mul hb
  rw [←plaquette_group_matrix] at hca hcb
  have hla:=collar_chord_lt _ hca
  have hlb:=collar_chord_lt _ hcb
  rw [plaquette_group_matrix] at hla hlb
  change ‖(1:Mat2)-plaquette (Magnetic.lift (rawGaugeMove (specialGauge g) U)) (Magnetic.embed x) 0 2‖ < _ at hlb
  rw [specialGauge_magnetic_flip,sub_neg_eq_add] at hlb
  have ht:=norm_add_le ((1:Mat2)-plaquette (Magnetic.lift U) (Magnetic.embed x) 0 2)
    ((1:Mat2)+plaquette (Magnetic.lift U) (Magnetic.embed x) 0 2)
  rw [show (1:Mat2)-plaquette (Magnetic.lift U) (Magnetic.embed x) 0 2+(1+plaquette (Magnetic.lift U) (Magnetic.embed x) 0 2)=(2:ℂ) • (1:Mat2) by module,norm_smul,norm_one] at ht
  norm_num at ht
  linarith

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.specialGauge_magnetic_flip
#print axioms B7ActualOldOriginalObsGauge.actual_opposite_P_admission_disjoint
