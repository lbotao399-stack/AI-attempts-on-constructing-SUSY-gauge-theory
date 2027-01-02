import SelectedSector.SpinRegister
import SelectedSector.SurfaceAt

/-! The angular energy tail has no additional exceptional set in
the common probability space. Each retained central label uses the
same entire finite slot table, including the quartic direction. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 3300000

open NativeSchwartz
variable {H W L I J Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
    [Encodable I] [Encodable J] [MeasurableSpace Λ]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution (Bool × W)}
    {C : Common S F Λ}
variable {D : Heat F L I J} {X : ℕ → ActualGroundAtom F}
variable {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J₀ : Current Q bar s}
    {Z : Catalogue W} {a : OriginalRealCompactTest} {R : Bundle D X C}

variable [MeasurableSpace L] {B : SpinKinematics D.P.action} (O : SpinRegister D J₀ B)
    (R : Bundle D X C) (l : Λ) (n : Laws J₀ (R.raw l).fields)
    (e : Eligible C (R.spectrum l) (R.raw l).fields)
variable {α : Type} {ρ : SphereLaw} {G₀ : SphereFlows α}
    {E₀ : Type} [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀]
    {A₀ : AngleModes ρ G₀ E₀} {m : ℕ} {T₀ : SlotTable E₀ W m}

theorem Bundle.surface {p : W →ₗ[ℂ] SlotSpace m}
    (b : SignedSurface F J₀ O.axis A₀ (T₀.extend p) (commonTests F)) :
    SurfaceAt (Z:=n.sector e) n (O.lift B R l n e) A₀ T₀ p :=
  (R.facts l).links.surfaceAt (Z:=n.sector e) n (n.same e).1 (O.lift B R l n e) A₀ b

#print axioms XuGap.SelectedSector.Bundle.surface
end XuGap.SelectedSector
