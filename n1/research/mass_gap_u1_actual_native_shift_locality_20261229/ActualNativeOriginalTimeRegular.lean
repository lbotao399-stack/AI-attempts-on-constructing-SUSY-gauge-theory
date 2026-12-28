import XuGap.ActualNativeSpinVariation
import XuGap.ActualNativeD3Contract
import XuGap.ActualSuperalgebraRep
import XuGap.ActualTimeFamilyRegular
import XuGap.ActualFiniteBandUltralimitNativeLinearGraph

noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert

theorem actualEnd_negOneSmul {D : Type*} [AddCommGroup D] [Module ℂ D] (A : Module.End ℂ D) :
    (-1:ℂ) • A = -A := by
  apply LinearMap.ext
  intro v
  change (-1:ℂ) • A v = -A v
  exact neg_one_smul ℂ _

variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group L] [TopologicalSpace L] {S : JointSpectrum H} (X : ContinuumSector S L ι)
  (U : Ultrafilter ℕ) (e : ℕ → ℝ) (hp : ∀ n, 0 < e n)
variable (F : ℕ → ℕ → Module.End ℂ S.resolution.smooth)
  (hF : ∀ r, OriginalRowModel S e hp (F r))

set_option maxHeartbeats 1500000 in
theorem actualNativeOriginalTimeRegular
    (hder : ∀ r i, (actualOriginalP X e 0 i) * F r i -
      F r i * (actualOriginalP X e 0 i) = F (r+1) i)
    (hstrong : ∀ r, ∃ C : ℝ, 0 ≤ C ∧ ∀ j k, ∀ᶠ i in (U : Filter ℕ),
      ‖nativeWindowData S e (actualRowBlocks S e hp (F r) (hF r)) j k i‖ ≤
        C*(1+(j:ℝ)+k)/(1+|(j:ℝ)-k|)^3) :
    EnergyRegular (actualN (actualJointSpectrum U S e (fun n=>(hp n).le) hp))
      ((actualRowRapid U S e hp (F 0) (hF 0)).linear _) := by
  let T := actualJointSpectrum U S e (fun n=>(hp n).le) hp
  let A (r : ℕ) := actualRowRapid U S e hp (F r) (hF r)
  change EnergyRegular (actualN T) ((A 0).linear T.resolution)
  apply actualTimeFamily_regular T A
  · intro r
    let P := actualPOp X e hp 0
    have he : actualEnergyGenerator T = P.native hp U :=
      (actualSuperalgebra_energy T (actualNativeSuperalgebra X e hp U)
        (actualNativeSuperalgebra_generators X e hp U)).symm
    have hEq (i : ℕ) : P.F i * F r i + (-1:ℂ) • (F r i * P.F i) = F (r+1) i := by
      rw [actualEnd_negOneSmul, ←sub_eq_add_neg]
      exact hder r i
    have hh := actualDiagonal_mixed_native U S e hp P (F r) (F (r+1)) (hF r) (hF (r+1)) (-1) hEq
    have hEq' : P.native hp U * (A r).linear T.resolution -
        (A r).linear T.resolution * P.native hp U = (A (r+1)).linear T.resolution := by
      rw [actualEnd_negOneSmul,← sub_eq_add_neg] at hh
      exact hh
    rw [actualN,he,gradedAction_even,add_mul,mul_add,one_mul,mul_one]
    calc
      _ = P.native hp U * (A r).linear T.resolution - (A r).linear T.resolution * P.native hp U := by abel
      _ = _ := hEq'
  · intro r
    obtain ⟨C,hC,hr⟩ := hstrong r
    refine ⟨8*C,by positivity,fun x => ?_⟩
    exact nativeActualRapidMap_linear_graph U S e (fun n=>(hp n).le)
      (actualRowBlocks S e hp (F r) (hF r)) hp (hF r).degree (hF r).rows C hC hr x

#print axioms XuGap.ActualUltraPreHilbert.actualEnd_negOneSmul
#print axioms XuGap.ActualUltraPreHilbert.actualNativeOriginalTimeRegular
end ActualUltraPreHilbert
end XuGap
