import SectorGap.TaggedCharges

/-!
# The full off-diagonal stress measurement at κ = 2

The trace correction contributes twice the difference of the two
mixed Pauli entries. The derivative in all three blocks is the one
computed from the two physical charge actions.
-/

noncomputable section
open XuGap XuGap.NativeSchwartz
open scoped ComplexConjugate

namespace SectorGap.Tagged

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ (Bool × V)} (F : PointMultiplet Z.fields.susy V τ)

theorem current_stress {κ : ℝ} (hk : κ ≠ 0) (x y : SpinSlot) :
    (Complex.I*κ:ℂ) • currentStress F κ x y =
      (1/2:ℂ) • (currentPair F x y + currentPair F y x) := by
  have d : (κ : ℂ) ≠ 0 := by exact_mod_cast hk
  have e : (Complex.I*κ:ℂ) * (2*Complex.I*κ)⁻¹ = 1/2 := by
    field_simp [Complex.I_ne_zero]
    ring
  rw [currentStress,smul_smul,e]

theorem mixed_stress {κ : ℝ} (hk : κ ≠ 0) (i k : Fin 2) :
    (Complex.I*κ:ℂ) • currentStress F κ (i,0) (k,1) =
      actualCommonStressMixed F.Q F.bar F.deriv F.J i k :=
  current_stress F hk _ _

theorem correction {κ : ℝ} (hk : κ ≠ 0) :
    (Complex.I*κ:ℂ) • traceCorrection (currentStress F κ) =
      -(2:ℂ) • (actualCommonStressMixed F.Q F.bar F.deriv F.J 0 1 -
        actualCommonStressMixed F.Q F.bar F.deriv F.J 1 0) := by
  have symm (x y : SpinSlot) : currentStress F κ x y = currentStress F κ y x := by
    rw [currentStress,currentStress,add_comm (currentPair F x y)]
  rw [traceCorrection,symm (0,1) (1,0),symm (1,1) (0,0),
    smul_neg,smul_add,smul_sub,smul_sub,mixed_stress F hk,mixed_stress F hk]
  module

theorem blocks {κ : ℝ} (hk : κ ≠ 0) :
    ActualCommonFullStressBlocks F.Q F.bar F.deriv F.J (fzStress F κ) (κ:=κ) := by
  refine ⟨fz_symmetric F κ,?_,?_,?_⟩
  · intro i k
    rw [fzStress,show spinMetric (i,0) (k,0) = 0 by simp [spinMetric,spinEps],
      zero_smul,add_zero]
    exact current_stress F hk _ _
  · intro i k
    rw [fzStress,show spinMetric (i,0) (k,1) = spinEpsilon i k by
      simp [spinMetric,spinEps,spinEpsilon],smul_add,mixed_stress F hk,smul_comm (Complex.I * (κ:ℂ)),
      correction F hk,neg_smul,smul_neg,← sub_eq_add_neg]
  · intro i k
    rw [fzStress,show spinMetric (i,1) (k,1) = 0 by simp [spinMetric,spinEps],
      zero_smul,add_zero]
    exact current_stress F hk _ _

theorem original_blocks :
    ActualCommonFullStressBlocks (fun i => descentPhase • unturn F.Q i)
      (fun i => descentPhase • unturn F.bar i)
      (actualCommonClassDeriv (unturn F.Q) (unturn F.bar)) F.J (fzStress F 2) (κ:=2) := by
  rw [restore,restore,derivative]
  exact blocks F two_ne_zero

namespace Labels

variable {F} {C : MultipletChart Z F} (L : Labels C)

def dagger (M : V →ₛₗ[starRingEnd ℂ] V) : L.space →ₛₗ[starRingEnd ℂ] L.space :=
  actualCommonPullDagger Z L.operators L.anchors L.equiv M

theorem normalized (M : V →ₛₗ[starRingEnd ℂ] V)
    (hc : ∀ p w, Z.fields.conjugate (p,w) = (p,M w))
    (ward : ActualOriginalStressWard (Z:=Z) (fun j => (false,upperStress (fzStress F 2) j 0))) :
    ActualNormalizedChart L.faithful 2 (L.dagger M) :=
  actualTaggedCommonNormalizedChart Z L.operators L.anchors (R C) L.read L.grade L.part
    L.add L.project L.detect (unturn F.Q) (unturn F.bar) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) F.J (fun _ _ => rfl) L.current (fzStress F 2) M hc
    (original_blocks F) ward

end Labels
end SectorGap.Tagged

#print axioms SectorGap.Tagged.current_stress
#print axioms SectorGap.Tagged.mixed_stress
#print axioms SectorGap.Tagged.correction
#print axioms SectorGap.Tagged.blocks
#print axioms SectorGap.Tagged.original_blocks
#print axioms SectorGap.Tagged.Labels.normalized
