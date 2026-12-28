import XuGap.BackRadial
import XuGap.NullAdjoint
import XuGap.MovingGraph

/-!
# Taking adjoints inside the finite radial integral
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}

variable {C} {s f b : V} {v : ℂ} {u z : WeylPair}
  {K : WeylPair →ₗ[ℂ] ℝ → H →L[ℂ] H} {w : Momentum} {R S : ℝ} {χ : CompactTransfer}
open ContinuousLinearMap
variable {c δ : ℝ}

def operatorDagger : (H →L[ℂ] H) →L[ℝ] (H →L[ℂ] H) where
  toFun := adjoint
  map_add' := map_add _
  map_smul' a b := by
    simp only [← Complex.coe_smul,map_smulₛₗ,Complex.conj_ofReal,RingHom.id_apply]
  cont := adjoint.continuous

theorem ContinuumSector.shift_adjoint (Z : ContinuumSector J Λ ι)
    (c : ℝ) (w : Momentum) (A : H →L[ℂ] H) :
    adjoint (Z.shell.shift c w A) = Z.shell.shift c w (adjoint A) := by
  rw [Z.shift_act,Z.shift_act,J.transport_adjoint,J.compressed_adjoint]

theorem MultipletChart.back_integral (hx : x ≠ 0)
    (A : MovingSite F x u z f (F.rayCurrent u) (F.oneForm (spaceVector x) (conj u)) b)
    (χ : CompactTransfer) (c δ : ℝ) :
    Z.shell.bandRead χ.test c δ (adjoint (C.radialPart x f u b c)) =
      radialSum (C.backM χ x f u b) c δ := by
  let d := (Z.shell.bandRead χ.test c δ).restrictScalars ℝ
  have k := (d.comp operatorDagger).intervalIntegral_comp_comm
    ((A.logM_cont C hx c).intervalIntegrable (μ := volume) 0 (Real.log c⁻¹))
  exact k.symm

#print axioms XuGap.ContinuumSector.shift_adjoint
#print axioms XuGap.MultipletChart.back_integral

end XuGap
