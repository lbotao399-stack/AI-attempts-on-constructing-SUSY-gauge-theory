import Mathlib

/-! Actual fixed tree-slice stationary force coefficient receiver.
The two lowest coefficients of the same force equation determine
v1 and v2 by the same true inverse K^-1; no inversion on gauge roots. -/
noncomputable section
namespace XuGap.ActualStationaryForceJets948
variable {E B F : Type*}
  [AddCommGroup E] [Module ℝ E] [AddCommGroup B] [Module ℝ B]
  [AddCommGroup F] [Module ℝ F]

/-- Coefficient normalization is Taylor, not twice the coefficient. -/
structure ForceJets where
  K : E →ₗ[ℝ] F
  L : F →ₗ[ℝ] E
  left : Function.LeftInverse L K
  coarse : B →ₗ[ℝ] F
  fineFine : E →ₗ[ℝ] E →ₗ[ℝ] F
  fineCoarse : E →ₗ[ℝ] B →ₗ[ℝ] F
  coarseCoarse : B →ₗ[ℝ] B →ₗ[ℝ] F

def quadratic (J : ForceJets (E:=E) (B:=B) (F:=F)) (v : E) (b : B) : F :=
  J.fineFine v v + J.fineCoarse v b + J.coarseCoarse b b

theorem solve_linear (J : ForceJets (E:=E) (B:=B) (F:=F)) (v : E) (z : F)
    (h : J.K v+z=0) : v= -(J.L z) := by
  have p := congrArg J.L h
  rw [map_add,J.left,map_zero] at p
  exact eq_neg_of_add_eq_zero_left p

def first (J : ForceJets (E:=E) (B:=B) (F:=F)) (b : B) := -(J.L (J.coarse b))
def second (J : ForceJets (E:=E) (B:=B) (F:=F)) (b : B) := -(J.L (quadratic J (first J b) b))

theorem actual_force (J : ForceJets (E:=E) (B:=B) (F:=F)) (b : B) (v1 v2 : E)
    (h1 : J.K v1+J.coarse b=0) (h2 : J.K v2+quadratic J v1 b=0) :
    v1=first J b ∧ v2=second J b := by
  have p := solve_linear J v1 _ h1
  change v1=first J b at p
  rw [p] at h2
  exact ⟨p,solve_linear J v2 _ h2⟩

/-- Polarization retains the two orders of each true fine-fine and
coarse-coarse marked term, plus the two fine/coarse placements. -/
theorem quadratic_polarization (J : ForceJets (E:=E) (B:=B) (F:=F)) (v w : E) (b c : B) :
    quadratic J (v+w) (b+c)-quadratic J v b-quadratic J w c =
      J.fineFine v w+J.fineFine w v+J.fineCoarse v c+J.fineCoarse w b+
        J.coarseCoarse b c+J.coarseCoarse c b := by
  simp only [quadratic,map_add,LinearMap.add_apply]
  abel

end XuGap.ActualStationaryForceJets948
end

#print axioms XuGap.ActualStationaryForceJets948.actual_force
#print axioms XuGap.ActualStationaryForceJets948.quadratic_polarization
