import SelectedSector.Terminal

/-! Recover the exact register and the scalar commutant together with
the invariant mass floor, on the originally supplied spectral measure. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 2500000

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
variable {I : Labels b q bar} {τ : ℕ → ℝ} {D : Catalogue W}

def Source (U : Raw S W L) (C : Common S₀ F Λ) (J : Current Q bar s)
    (D : Catalogue W) (P : Periodic A ξ ξP) (R : Extraction) (I : Labels b q bar)
    (τ : ℕ → ℝ) : Prop :=
  ∀ e : Eligible C S U.fields, ∃ (n : Laws J U.fields) (B : SpinKinematics U.A.action)
    (O : Orbit J (n.motion e) B), D.covers n.tags ∧ NeutralAction (n.motion e) I neutral ∧
    ∃ (Ω E₀ E₁ T : Type) (_ : MeasurableSpace Ω)
      (_ : NormedAddCommGroup E₀) (_ : InnerProductSpace ℂ E₀) (_ : FiniteDimensional ℂ E₀)
      (_ : NormedAddCommGroup E₁) (_ : InnerProductSpace ℂ E₁) (_ : FiniteDimensional ℂ E₁),
      Lines (Z:=n.sector e) n O P R I τ Ω E₀ E₁ T

def Raw.gap (U : Raw S W L) (d : ℝ) : Prop :=
  0 < d ∧ S.HP d = 0 ∧
    LinearMap.range (S.cut d).toLinearMap = Submodule.span ℂ ({(U.Ω:H)} : Set H) ∧
    ∀ p ∈ jointSupport S.μ, p = 0 ∨ d^2 ≤ p.1^2-‖p.2‖^2

def Realized (U : Raw S W L) (C : Common S₀ F Λ) (J : Current Q bar s) (ξ : ℂ) : Prop :=
  ∃ (n : Laws J U.fields) (e : Eligible C S U.fields),
    (n.sector e).fields = U.fields ∧ (n.sector e).action = U.A.action ∧
    (n.registry e).scalar (false,s) = point U.fields (false,s) ∧
    (n.registry e).scalar (false,s) ^ 2 = ξ ∧ (n.registry e).scalar (false,s) ≠ 0 ∧
    (∀ f : OriginalRealCompactTest,
      ((n.sector e).fields.smear (false,s) f.val).act = (n.anchors.fz f).scalar) ∧
    J.calibrated U.fields ∧
    (∀ X : H →L[ℂ] H, GraphComm S.resolution.dense ((n.sector e).fields.fields univ) X →
      ∃ c : ℂ, X = c • 1) ∧ ∃ d, U.gap d

theorem Source.application (h : Source U C J D P R I τ) (hτ : Tendsto τ atTop atTop)
    (e : Eligible C S U.fields) (sq : point U.fields (false,s) ^ 2 = ξ) (hn : ξ ≠ 0)
    (cal : (∀ i, CoreAdjoint (U.fields.raisedP i) (U.fields.raisedP i)) →
      ∀ b : Tags U.fields Q bar, D.covers b → J.calibrated U.fields) :
    Realized U C J ξ := by
  obtain ⟨n,B,O,k,f,Ω,E₀,E₁,T,_,_,_,_,_,_,_,a⟩ := h e
  have hc := cal (n.sector e).raised_adjoint n.tags k
  have h0 : point U.fields (false,s) ≠ 0 := fun he => hn (by rw [←sq,he]; norm_num)
  exact ⟨n,e,rfl,rfl,rfl,sq,h0,n.scalar,hc,n.pure e,a.terminal hτ f hc (cap U.A B) sq hn⟩

#print axioms XuGap.SelectedSector.Source
#print axioms XuGap.SelectedSector.Raw.gap
#print axioms XuGap.SelectedSector.Realized
#print axioms XuGap.SelectedSector.Source.application
end XuGap.SelectedSector
