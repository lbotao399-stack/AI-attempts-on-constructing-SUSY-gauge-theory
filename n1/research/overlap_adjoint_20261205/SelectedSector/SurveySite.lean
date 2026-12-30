import SelectedSector.SurveySector
import SelectedSector.SpinRegister
import SelectedSector.SiteSource

/-! The remaining site measurements use the inherited multiplet.
Every label, charge and spin operation has already been registered
on the common heat data. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 3900000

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

def SiteTests (R : Bundle D X C) (N : Laws J₀ F) (O : SpinRegister D J₀ B)
    (I₀ : Labels b q bar) (neutral : Submodule ℂ E) (r : ℕ → ℝ) (l : Λ) : Prop :=
  ∀ (hd : Separated (R.raw l).fields) (e : Eligible C (R.spectrum l) (R.raw l).fields),
    let n := R.laws N l hd
    Nonempty (Site (Z:=n.sector e) n (O.lift B R l n e) I₀ neutral r)

variable [IsTopologicalGroup L] [BorelSpace L] [LocallyCompactSpace L]
    [SecondCountableTopology L]

omit [FiniteDimensional ℂ V] in
theorem Registered.apply {l : Λ} {r : ℕ → ℝ} (h : Registered R N ξ l)
    (a : ScalarShell b q neutral) (hn : ξ ≠ 0) (hs : SiteTests R N O I₀ neutral r l) :
    Realized (R.raw l) C J₀ ξ := by
  obtain ⟨hd,e,rec,hc,hv,sq⟩ := h
  let n := R.laws N l hd
  obtain ⟨m⟩ := hs hd e
  obtain ⟨t⟩ := extraction_exists
  have h0 : point (R.raw l).fields (false,s) ^ 2 ≠ 0 := by rw [←hv,sq]; exact hn
  exact ⟨n,e,rfl,rfl,rfl,sq,fun hx => h0 (by rw [←hv,hx]; norm_num),
    n.scalar,hc,rec.pure,m.terminal a t hc (cap (R.raw l).A (R.spin l B)) h0⟩

#print axioms XuGap.SelectedSector.SiteTests
#print axioms XuGap.SelectedSector.Registered.apply
end XuGap.SelectedSector
