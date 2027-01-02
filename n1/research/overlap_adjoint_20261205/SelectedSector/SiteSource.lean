import SelectedSector.Site
import SelectedSector.Application

/-! The selected inputs on one exact charge and field register.
The dotted component is the one on the common A history. Only
the separation sequence of that same history is used. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 2700000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}
variable {W L : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
variable {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J : Current Q bar s} {U : Raw S W L}
    {Λ : Type} [MeasurableSpace Λ] {H₀ : Type} [NormedAddCommGroup H₀]
    [InnerProductSpace ℂ H₀] [CompleteSpace H₀] {S₀ : JointSpectrum H₀}
    {F : ContinuumFields S₀.resolution (Bool × W)} {C : Common S₀ F Λ}
variable [MeasurableSpace L] [IsTopologicalGroup L] [BorelSpace L]
    [LocallyCompactSpace L] [SecondCountableTopology L]
variable {E V Y G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup Y] [Module ℂ Y] [Fintype G]
    {b : Y →ₗ[ℂ] E} {q : E →ₗ[ℂ] V} {neutral : Submodule ℂ E}
    {A : Rotations b q neutral G}
variable {ξ ξP : ℂ} {P : Periodic A ξ ξP} {R : Extraction}
variable {I : Labels b q bar} {r : ℕ → ℝ} {D : Catalogue W}


def SiteSource (U : Raw S W L) (C : Common S₀ F Λ) (J : Current Q bar s)
    (D : Catalogue W) (I : Labels b q bar) (neutral : Submodule ℂ E) (r : ℕ → ℝ) : Prop :=
  ∀ e : Eligible C S U.fields, ∃ (n : Laws J U.fields) (B : SpinKinematics U.A.action)
    (O : Orbit J (n.motion e) B), D.covers n.tags ∧
    Nonempty (Site (Z:=n.sector e) n O I neutral r)

omit [FiniteDimensional ℂ V] in
theorem SiteSource.application (h : SiteSource U C J D I neutral r)
    (a : ScalarShell b q neutral) (R : Extraction)
    (e : Eligible C S U.fields) (sq : point U.fields (false,s) ^ 2 = ξ) (hn : ξ ≠ 0)
    (cal : (∀ i, CoreAdjoint (U.fields.raisedP i) (U.fields.raisedP i)) →
      ∀ b : Tags U.fields Q bar, D.covers b → J.calibrated U.fields) :
    Realized U C J ξ := by
  obtain ⟨n,B,O,k,⟨m⟩⟩ := h e
  have hc := cal (n.sector e).raised_adjoint n.tags k
  have h0 : point U.fields (false,s) ≠ 0 := fun he => hn (by rw [←sq,he]; norm_num)
  exact ⟨n,e,rfl,rfl,rfl,sq,h0,n.scalar,hc,n.pure e,m.terminal a R hc (cap U.A B)
    (by change point U.fields (false,s) ^ 2 ≠ 0; rw [sq]; exact hn)⟩

#print axioms XuGap.SelectedSector.SiteSource
#print axioms XuGap.SelectedSector.SiteSource.application
end XuGap.SelectedSector
