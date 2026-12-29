import XuGap.ActualStationaryReflectedRoster948
import XuGap.ActualStationaryTwoPhaseReality948

/-! Physical original stationary finite coefficients and their
literal native reflected coordinates. Exact matrix algebra and
ordered subtraction commute with the same push. -/
noncomputable section
namespace XuGap.ActualStationaryReflectedJet948
open scoped Matrix BigOperators
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Slot Op)
open XuGap.ActualNativePhysicalSignMatrix
open XuGap.ActualStationaryReflectedGraphRegistration948
open XuGap.ActualStationaryReflectedPullSeries948
open XuGap.ActualStationaryGeneratedJets948
open XuGap.ActualStationaryTwoPhaseReality948
variable {n:ℕ} [NeZero n]
local notation "Nav" => Matrix (FullIndex n) (FullIndex n) ℂ

theorem pull_injective:Function.Injective (pullMatrix (n:=n)):=by
  intro A B h
  have e:=congrArg pushMatrix h
  simpa [push_pull] using e

theorem push_mul (A B:Op n):pushMatrix (A*B)=pushMatrix A*pushMatrix B:=by
  apply pull_injective
  rw [pull_push,pull_mul,pull_push,pull_push]

theorem push_add (A B:Op n):pushMatrix (A+B)=pushMatrix A+pushMatrix B:=by
  apply pull_injective
  rw [pull_push,pull_add,pull_push,pull_push]

theorem push_sub (A B:Op n):pushMatrix (A-B)=pushMatrix A-pushMatrix B:=by
  apply pull_injective
  rw [pull_push,pull_sub',pull_push,pull_push]

theorem push_one:pushMatrix (1:Op n)=1:=by
  apply pull_injective
  rw [pull_push,pull_one']

theorem push_zero:pushMatrix (0:Op n)=0:=by
  apply pull_injective
  rw [pull_push,pull_zero]

theorem push_neg (A:Op n):pushMatrix (-A)= -pushMatrix A:=by
  apply pull_injective
  rw [pull_push,pull_neg',pull_push]

def pushJet (A:Jet (R:=Op n)):Jet (R:=Nav):=⟨pushMatrix A.c0,pushMatrix A.c1,pushMatrix A.c2⟩

theorem push_jet_mul (A B:Jet (R:=Op n)):
    pushJet (ActualStationaryGeneratedJets948.mul A B)=ActualStationaryGeneratedJets948.mul (pushJet A) (pushJet B):=by
  apply jet_ext <;> simp [pushJet,ActualStationaryGeneratedJets948.mul,push_add,push_mul]

theorem push_jet_sub (A B:Jet (R:=Op n)):
    pushJet (ActualStationaryGeneratedJets948.sub A B)=ActualStationaryGeneratedJets948.sub (pushJet A) (pushJet B):=by
  apply jet_ext <;> simp [pushJet,ActualStationaryGeneratedJets948.sub,push_sub]

theorem push_jet_neg (A:Jet (R:=Op n)):
    pushJet (ActualStationaryGeneratedJets948.neg A)=ActualStationaryGeneratedJets948.neg (pushJet A):=by
  apply jet_ext <;> simp [pushJet,ActualStationaryGeneratedJets948.neg,push_neg]

theorem push_jet_one:pushJet (ActualStationaryGeneratedJets948.one (R:=Op n))=ActualStationaryGeneratedJets948.one:=by
  apply jet_ext <;> simp [pushJet,ActualStationaryGeneratedJets948.one,push_one,push_zero]

theorem push_actual_unmatched (H Dd Q D G:Jet (R:=Op n)):
    pushJet (unmatched H Dd Q D G)=unmatched (pushJet H) (pushJet Dd) (pushJet Q) (pushJet D) (pushJet G):=by
  unfold unmatched coarseOutput lowerOutput triple
  simp only [push_jet_mul,push_jet_sub,push_jet_neg,push_jet_one]

end XuGap.ActualStationaryReflectedJet948
end
#print axioms XuGap.ActualStationaryReflectedJet948.pull_injective
#print axioms XuGap.ActualStationaryReflectedJet948.push_mul
#print axioms XuGap.ActualStationaryReflectedJet948.push_add
#print axioms XuGap.ActualStationaryReflectedJet948.push_sub
#print axioms XuGap.ActualStationaryReflectedJet948.push_one
#print axioms XuGap.ActualStationaryReflectedJet948.push_zero
#print axioms XuGap.ActualStationaryReflectedJet948.push_neg
#print axioms XuGap.ActualStationaryReflectedJet948.push_jet_mul
#print axioms XuGap.ActualStationaryReflectedJet948.push_jet_sub
#print axioms XuGap.ActualStationaryReflectedJet948.push_jet_neg
#print axioms XuGap.ActualStationaryReflectedJet948.push_jet_one
#print axioms XuGap.ActualStationaryReflectedJet948.push_actual_unmatched
