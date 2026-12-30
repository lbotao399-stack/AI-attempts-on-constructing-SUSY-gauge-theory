import Recovered.Gap
import Recovered.Admission

/-! A single pair of matched original readings suffices, conditionally, even when contact mass escapes. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
open XuGap.MagneticFock947
open Filter Topology MeasureTheory
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualStationaryReflectedGraphRegistration948
open XuGap.ActualMagneticGraphProjector
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {p : PatchChoice} {S : MagneticScales} {d : Caps}
variable {a r J D e W b : ℝ} {U V : Config S.n}
variable {t : Scale p S d a r J D e W} {z : Table d S.n a}
variable {q : U ∈ patch (reference p.s.ε S.n) ((S.n:ℝ)⁻¹^4)}
variable {h : V ∈ patch 1 ((S.n:ℝ)⁻¹^2)}
open XuGap.NativePTransitions947 (Mat)
open scoped Matrix.L2OpNorm
variable {G B β : ℝ}
variable {g : Law p.s S d} {k : ℕ}
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {L : Micro S} {δ η : ℝ}
variable {Y : Readings t z g k} {T : Chain L.side S.n}
variable {ρ σ θ : ℝ}
variable {x₀ : Sight p} {ε : ℝ} {f₁ f₂ : C(UnitBox,ℝ)}
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {s : Simultaneous x₀ f₁ f₂ ε S d a r J D e W} {b₀ : Terms s.scale}
variable {F : Boxes S} {I : ℕ → ℕ} {z₀ : SectorLimits F I}
variable {R : ℕ → ℝ} {P : ∀ k, 0 < R k} {Z : ShellSelection P z₀}
variable {h₀ : C(PairBox,ℝ)}

variable (s : Simultaneous x₀ f₁ f₂ ε S d a r J D e W)
    {v u : Terms s.scale} (z₁ : ShellSelection P z₀)
variable {G₀ E₀ F₀ Y₀ I₀ J₀ α₀ : Type*} [Group G₀] [MeasurableSpace G₀]
    [NormedAddCommGroup E₀] [NormedSpace ℂ E₀] [FiniteDimensional ℂ E₀]
    [NormedAddCommGroup F₀] [NormedSpace ℂ F₀] [FiniteDimensional ℂ F₀]
    [AddCommGroup Y₀] [Module ℂ Y₀] {l₀ : Filter α₀}
    {P₁ : Separated I₀ E₀} {P₂ : Separated J₀ F₀}
    {M₁ : MovingProbes P₁ l₀} {M₂ : MovingProbes P₂ l₀}
    {R₁ : NeutralRing G₀ E₀ F₀ Y₀} {m₁ : E₀ →ₗ[ℂ] ℂ}
    [l₀.NeBot] [MeasurableMul G₀] [NormedSpace ℝ E₀] [NormedSpace ℝ F₀]
    {ξ : ℂ}


theorem same_pair_ward (g₀ : ∃ᶠ t in inOrder, Nonempty (SamePair v (z₀.stage t)))
    (h₁ : directed z₀ inOrder) : Receipts v v z₀ := same_pair s g₀ h₁.moves

theorem from_finite_families {G : ℕ → ℕ → Prop}
    (many : ∀ n : ℕ, ∃ᶠ j in atTop, ∀ i ≤ n, G i j)
    (a₀ : ∀ i j, G i j → Nonempty (SamePair v (F.fixed (I i) j)))
    (c : smallDefect F I G) :
    ∃ z : SectorLimits F I, Nonempty (ShellSelection (R:=fun _ => 1)
      (fun _ => zero_lt_one) z) ∧ allowed z G ∧ Receipts v v z := by
  obtain ⟨z,h,g⟩ := select_paid F I many
  refine ⟨z,h,g,same_pair_ward s ?_ (inherit_motion g c)⟩
  exact (g.mono fun _ b => a₀ _ _ b).frequently

theorem all_separated (h₁ : Receipts v u z₀) (c : Residuals R₁ M₁ M₂ m₁ ξ z₀) :
    (signal p z₁:ℂ) = ξ * (profiles S (3^p.j):ℂ) ∧
    0 < v.price / profiles S (3^p.j) ∧ v.price / profiles S (3^p.j) ≤ ξ.re ∧
    ξ.re ≤ u.cap / profiles S (3^p.j) ∧ ξ.im = 0 ∧
    (∀ f g : MagCoord → ℝ, Continuous f → Continuous g → isPeriodic f → isPeriodic g →
      tsupport f ×ˢ tsupport g ⊆ offPeriods →
      Tendsto (fun t => normalizedMass (z₀.stage t) f g) inOrder
        (𝓝 (ξ * ((profileMass S f * profileMass S g : ℝ):ℂ)))) ∧
    (∀ ρ : ℝ, 0 < ρ → ∃ (x y : MagCoord) (δ : ℝ), 0 < δ ∧ δ < ρ ∧ δ < 1/2 ∧
      tsupport (cellBump δ x) ×ˢ tsupport (cellBump δ y) ⊆ offPeriods ∧
      detects z₀ (cellBump δ x) (cellBump δ y)) := by
  obtain ⟨r₁,r₂,r₃,r₄,r₅⟩ := neutral_scalar s z₁ h₁ c
  have H := hold s h₁.upper h₁.moves
  have j := one_suffices H z₁
  refine ⟨r₁,r₂,r₃,r₄,r₅,?_,fun _ m => z₁.small j (sight_away p)
    (v.price_pos.trans_le (signal_lower s h₁.lower j)) m⟩
  intro f g cf cg pf pg e₀
  have b := (both_units s z₁ h₁.lower h₁.upper h₁.moves).2 f g cf cg pf pg e₀
  rw [Complex.ofReal_mul,scalar_read z₁ H p c] at b
  exact b

theorem finite_or_divergent (h₁ : opened v z₀) :
    (finitePairs z₀ ∧ SigmaFinite z₁.exterior ∧ (∀ᵐ z ∂z₁.exterior, z ∈ distinctSites) ∧
      0 < v.price ∧ v.price ≤ signal p z₁) ∨
    (∀ ρ : ℝ, 0 < ρ → ∃ (x y : MagCoord) (δ : ℝ), 0 < δ ∧ δ < ρ ∧ δ < 1/2 ∧
      tsupport (cellBump δ x) ×ˢ tsupport (cellBump δ y) ⊆ offPeriods ∧
      Tendsto (fun t => (normalizedMass (z₀.stage t) (cellBump δ x) (cellBump δ y)).re)
        inOrder atTop) := by
  rcases z₁.exclusive with ⟨b,j⟩|e
  · exact Or.inl ⟨b,z₁.sigma j,z₁.no_contact j,v.price_pos,signal_lower s h₁ j⟩
  exact Or.inr e.2

#print axioms XuGap.MagneticGrid.Recovered.same_pair_ward
#print axioms XuGap.MagneticGrid.Recovered.from_finite_families
#print axioms XuGap.MagneticGrid.Recovered.all_separated
#print axioms XuGap.MagneticGrid.Recovered.finite_or_divergent

end XuGap.MagneticGrid.Recovered
end
