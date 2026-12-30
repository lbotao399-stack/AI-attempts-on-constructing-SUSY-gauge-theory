import SelectedSector.CommonApplication
import SelectedSector.BundleSurface
import SelectedSector.RegisteredPatch

/-! Avoid both a chosen-label site hypothesis and a second
operator estimate. The original position representation is part
of the exact draw, including off a set of full measure. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 4600000

open NativeSchwartz
variable {H W L I J Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
    [Encodable I] [Encodable J] [MeasurableSpace Λ]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution (Bool × W)}
    {C : Common S F Λ}
variable {D : Heat F L I J} {X : ℕ → ActualGroundAtom F}
variable {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J₀ : Current Q bar s}
    {Z : Catalogue W} {a : OriginalRealCompactTest} {R : Bundle D X C}

variable {E V Y G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup Y] [Module ℂ Y] [Fintype G]
    {b : Y →ₗ[ℂ] E} {q : E →ₗ[ℂ] V} {neutral : Submodule ℂ E}
    {A : Rotations b q neutral G}
variable {ξ ξP : ℂ} {P : Periodic A ξ ξP}
    {I₀ : Labels b q bar} {X₀ : Sites} {g : G}

variable [MeasurableSpace L]
variable {B : SpinKinematics D.P.action} (N : Laws J₀ F) (O : SpinRegister D J₀ B)
variable {α : Type} {ρ : SphereLaw} {G₀ : SphereFlows α}
    {E₀ : Type} [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀]
    {A₀ : AngleModes ρ G₀ E₀} {m : ℕ} {T₀ : SlotTable E₀ W m}
    (h : CommonLab J₀ D.a D.z B.matrix D.P.action.positionEntry O.axis I₀ neutral X₀ A₀ T₀)
variable [IsTopologicalGroup L] [BorelSpace L] [LocallyCompactSpace L]
    [SecondCountableTopology L]

omit [MeasurableSpace L] [IsTopologicalGroup L] [BorelSpace L] [LocallyCompactSpace L]
    [SecondCountableTopology L] in
theorem Bundle.position_entry (R : Bundle D X C) (l : Λ) :
    (R.raw l).A.action.positionEntry = D.P.action.positionEntry := by
  exact congrArg (fun f : L → Momentum ≃ₗ[ℝ] Momentum =>
    fun g j k => (f g (euclidAxis k) j : ℂ)) (R.facts l).position

omit [FiniteDimensional ℂ V] in
theorem Registered.from_lab {l : Λ} (al : Registered R N ξ l)
    (empty : h.ward.empty ξ) (b₀ : SignedSurface F J₀ O.axis A₀ (T₀.extend h.slots.read) (commonTests F))
    (sh : ScalarShell b q neutral) (hn : ξ ≠ 0) : Realized (R.raw l) C J₀ ξ := by
  obtain ⟨hd,e,rec,hc,hv,sq⟩ := al
  let n := R.laws N l hd
  obtain ⟨t⟩ := extraction_exists
  have he := R.surface O l n e b₀
  exact ⟨n,e,rfl,rfl,rfl,sq,fun hz => hn (by rw [←sq,hz]; norm_num),n.scalar,hc,rec.pure,
    h.terminal (Z:=n.sector e) n (O.lift B R l n e) (R.facts l).labels (R.facts l).center
      rfl (R.position_entry l) rfl he empty sq hn sh t hc (cap (R.raw l).A (R.spin l B))⟩

#print axioms XuGap.SelectedSector.Bundle.position_entry
#print axioms XuGap.SelectedSector.Registered.from_lab
end XuGap.SelectedSector
