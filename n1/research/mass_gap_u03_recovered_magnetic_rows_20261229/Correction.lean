import Recovered.Product

/-! Keep the coefficient of the transport of the first degree. Only the constant projector enters the final correction. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualStationaryGeneratedJets948
open XuGap.ActualStationaryTwoPhaseReality948
variable {R : Type*} [Ring R]
variable {H U Q D Y : Jet (R := R)}

theorem broad_zero (H U Q D : Jet (R := R)) :
    unmatched H U Q D zeroJet = coarseOutput H U Q D := by
  apply jet_ext <;> simp [unmatched,lowerOutput,sub,zeroJet,triple,mul]

theorem broad_first (H U Q D : Jet (R := R)) :
    ActualStationaryTwoPhaseReality948.first H U Q D = (coarseOutput H U Q D).c1 := by rw [ActualStationaryTwoPhaseReality948.first,broad_zero]

theorem broad_project (h : mul H H = H) (U Q D : Jet (R := R)) :
    triple (sub one H) (coarseOutput H U Q D) H = coarseOutput H U Q D := by
  rw [← broad_zero,unmatched_sandwich]
  exact project_sandwich _ _ h

theorem correction (t : R)
    (h : triple (sub one H) Y H = Y) (h₀ : Y.c0 = 0) :
    Y.c2 - (lowerOutput H ⟨0,Y.c1,t⟩).c2 =
      (1-H.c0)*(Y.c2-t)*H.c0 := by
  have e := congrArg Jet.c2 h
  rw [triple2] at e
  simp only [sub,one,h₀,mul_zero,zero_mul,zero_add,add_zero,zero_sub] at e
  rw [lowerOutput,triple2]
  simp only [sub,one,mul_zero,zero_mul,zero_add,add_zero,zero_sub]
  linear_combination (norm := noncomm_ring) -e

theorem broad_second (t : R) (h : mul H H = H)
    (h₀ : (coarseOutput H U Q D).c0 = 0) :
    second H U Q D t =
      (1-H.c0)*((coarseOutput H U Q D).c2-t)*H.c0 := by
  unfold second degreeOne
  rw [broad_first]
  exact correction t (broad_project h U Q D) h₀

def rawOutput (H U Q D : Jet (R := R)) (t : R) :=
  ActualStationaryTwoPhaseReality948.first H U Q D + t + second H U Q D t

theorem corrected_raw (t : R) (h : mul H H = H)
    (h₀ : (coarseOutput H U Q D).c0 = 0) :
    rawOutput H U Q D t =
      (coarseOutput H U Q D).c1 + t +
      (1-H.c0)*((coarseOutput H U Q D).c2-t)*H.c0 := by
  rw [rawOutput,broad_first,broad_second t h h₀]

#print axioms XuGap.MagneticGrid.Recovered.broad_zero
#print axioms XuGap.MagneticGrid.Recovered.broad_first
#print axioms XuGap.MagneticGrid.Recovered.broad_project
#print axioms XuGap.MagneticGrid.Recovered.correction
#print axioms XuGap.MagneticGrid.Recovered.broad_second
#print axioms XuGap.MagneticGrid.Recovered.rawOutput
#print axioms XuGap.MagneticGrid.Recovered.corrected_raw

end XuGap.MagneticGrid.Recovered
end
