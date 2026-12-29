import XuGap.ActualStationaryReflectedJet948

/-! Correct physical→native reflected registration commutes with
the original two-stage degree-one and degree-two fit. Same actual
transport2 retained; hRaw equality follows from original physical
family read on transformed coefficient rosters. -/
noncomputable section
set_option maxHeartbeats 100000
set_option synthInstance.maxHeartbeats 5000
namespace XuGap.ActualStationaryReflectedTwoPhase948
open scoped Matrix BigOperators
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Slot Op)
open XuGap.ActualNativePhysicalSignMatrix
open XuGap.ActualStationaryReflectedGraphRegistration948
open XuGap.ActualStationaryReflectedRoster948 XuGap.ActualStationaryReflectedJet948
open XuGap.ActualStationaryGeneratedJets948 XuGap.ActualStationaryGeneratedRoster948
open XuGap.ActualStationaryTwoPhaseReality948
variable {n:ℕ} [NeZero n] {M L R:Type*}
local notation "NMat" => Matrix (FullIndex n) (FullIndex n) ℂ

theorem push_zeroJet:pushJet (zeroJet (R:=Op n))=zeroJet:=by
  apply jet_ext
  · exact push_zero
  · exact push_zero
  · exact push_zero

theorem push_first (H Dd Q D:Jet (R:=Op n)):
    pushMatrix (first H Dd Q D)=first (pushJet H) (pushJet Dd) (pushJet Q) (pushJet D) := by
  have hh := congrArg (fun J : Jet (R:=NMat) => J.c1) (push_actual_unmatched H Dd Q D zeroJet)
  rw [push_zeroJet] at hh
  change pushMatrix (first H Dd Q D) = first (pushJet H) (pushJet Dd) (pushJet Q) (pushJet D) at hh
  exact hh

theorem push_degreeOne (H Dd Q D:Jet (R:=Op n)) (transport2:Op n):
    pushJet (degreeOne H Dd Q D transport2)=
      degreeOne (pushJet H) (pushJet Dd) (pushJet Q) (pushJet D) (pushMatrix transport2) := by
  apply jet_ext
  · exact push_zero
  · exact push_first H Dd Q D
  · rfl

theorem push_second (H Dd Q D:Jet (R:=Op n)) (transport2:Op n):
    pushMatrix (second H Dd Q D transport2)=
      second (pushJet H) (pushJet Dd) (pushJet Q) (pushJet D) (pushMatrix transport2) := by
  have hh:=congrArg (fun J : Jet (R:=NMat) => J.c2) (push_actual_unmatched H Dd Q D (degreeOne H Dd Q D transport2))
  rw [push_degreeOne] at hh
  change pushMatrix (second H Dd Q D transport2) = second (pushJet H) (pushJet Dd) (pushJet Q) (pushJet D) (pushMatrix transport2) at hh
  exact hh

theorem actual_reflected_reg1 (A:Family (Slot n) M L 1) (u:M→ℂ)
    (H Dd Q D:Jet (R:=Op n)) (transport2:Op n)
    (hA:A.read u=first H Dd Q D+transport2):
    (pushFamily A).read u=first (pushJet H) (pushJet Dd) (pushJet Q) (pushJet D)+pushMatrix transport2:=by
  rw [pushFamily_read,hA,push_add,push_first]

theorem actual_reflected_reg2 (B:Family (Slot n) M R 2) (u:M→ℂ)
    (H Dd Q D:Jet (R:=Op n)) (transport2:Op n)
    (hB:B.read u=second H Dd Q D transport2):
    (pushFamily B).read u=second (pushJet H) (pushJet Dd) (pushJet Q) (pushJet D) (pushMatrix transport2):=by
  rw [pushFamily_read,hB,push_second]

end XuGap.ActualStationaryReflectedTwoPhase948
end
#print axioms XuGap.ActualStationaryReflectedTwoPhase948.push_zeroJet
#print axioms XuGap.ActualStationaryReflectedTwoPhase948.push_first
#print axioms XuGap.ActualStationaryReflectedTwoPhase948.push_degreeOne
#print axioms XuGap.ActualStationaryReflectedTwoPhase948.push_second
#print axioms XuGap.ActualStationaryReflectedTwoPhase948.actual_reflected_reg1
#print axioms XuGap.ActualStationaryReflectedTwoPhase948.actual_reflected_reg2
