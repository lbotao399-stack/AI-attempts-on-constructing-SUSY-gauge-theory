import B7ActualOldVacuumTwoCutMagneticGauge432

/-! Literal actual original Magnetic.seamLink rule and gauge covariance
under deck-conjugated stored endpoint. Draft: no full physical Fock
invariance asserted. -/
noncomputable section
namespace B7ActualOldVacuumTwoCut
open XuGap.ActualFiniteSU2OverlapU01
variable (P:ℕ)(hP:2≤P)[NeZero (2*P)]
variable (Ω:Fin 4→SU2)

def seamLinkOf (U:Config (2*P))(e:Link (2*P)):SU2 :=
  if (coord e.1 e.2).val+1=2*P then U e*Ω e.2 else U e

theorem seamLinkOf_moved (U:Config (2*P))(e:Link (2*P)):
    seamLinkOf P Ω (movedSeam P hP Ω U) e =
      cutGaugeSeam P hP Ω U e.1 * seamLinkOf P Ω U e *
        (cutGaugeSeam P hP Ω U (advance e.1 e.2))⁻¹:=by
  unfold seamLinkOf movedSeam endpointGauge
  split <;> simp_all [mul_assoc]

theorem seamLinkOf_exit (U:Config (2*P))(x:Spatial P):
    seamLinkOf P Ω (movedSeam P hP Ω U) (exit P hP x)=Ω 3:=by
  unfold seamLinkOf
  have h:(coord (exit P hP x).1 (exit P hP x).2).val+1=2*P:=by simp [exit,coord,siteAt,exitRow];omega
  rw [if_pos h,exitSeam_fixed]
  simp [exit]

end B7ActualOldVacuumTwoCut

#print axioms B7ActualOldVacuumTwoCut.seamLinkOf_moved
#print axioms B7ActualOldVacuumTwoCut.seamLinkOf_exit
