import XuGap.OrbitReality
import XuGap.ReflectedTest

/-!
# Backward orientation of the root and primitive on the same shell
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

def reverseGradient (K : WeylPair →ₗ[ℂ] ℝ → H →L[ℂ] H) :
    WeylPair →ₗ[ℂ] ℝ → H →L[ℂ] H where
  toFun u := reverseOperator (K (conj u))
  map_add' := by intros; rw [map_add,map_add,map_add]
  map_smul' := by
    intro a u
    have h : conj (a • u) = conj a • conj u := by ext j; simp
    rw [h,map_smul,map_smulₛₗ,starRingEnd_self_apply]
    rfl

theorem ContinuumSector.back_root (Z : ContinuumSector J Λ ι) (χ : CompactTransfer)
    (hc : 0 < c) (hδ : 0 < δ) (A : CompressedSpinor H)
    (v : ℂ) (u : WeylPair) (w : Momentum) :
    Z.shell.bandRead χ.reflect.test c δ
      (v • (Z.shell.orbit A u c ((1/2:ℝ) • w) +
        Z.shell.orbit A u c (-((1/2:ℝ) • w)))) =
      shellRead (χ.root v ((δ*c) • pauliFlip w)).test (δ*c) (Z.shell.reflect.orbit A u c) := by
  rw [Z.read_root χ.reflect hc hδ,χ.flipped_root]
  exact congrFun (congrFun
    (DFunLike.congr_fun (Z.shell.swap_read (χ.root v ((δ*c) • pauliFlip w))) (onRay A u)) c) δ

theorem ContinuumSector.back_gradient (Z : ContinuumSector J Λ ι) (χ : CompactTransfer)
    (hc : 0 < c) (hδ : 0 < δ) (u : WeylPair) (K : WeylPair →ₗ[ℂ] ℝ → H →L[ℂ] H) :
    Z.shell.bandRead χ.reflect.test c δ (J.rayAct u c (adjoint (K (conj u) c))) =
      Z.shell.reflect.gradient (reverseGradient K) u
        (χ.directional (spinRay (conj u))).test c δ := by
  change Z.shell.bandRead _ _ _ (J.rayAct u c (reverseGradient K u c)) = _
  rw [Z.read_gradient χ.reflect hc hδ,χ.flipped_axis]
  change shellFrequency (Z.shell.read _ (reverseGradient K u)) c δ =
    shellFrequency (Z.shell.reflect.read _ (reverseGradient K u)) c δ
  rw [Z.shell.swap_read]

#print axioms XuGap.ContinuumSector.back_root
#print axioms XuGap.ContinuumSector.back_gradient

end XuGap
