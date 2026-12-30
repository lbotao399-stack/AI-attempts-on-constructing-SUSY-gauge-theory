import Recovered.Assembly

/-! The four-space scalar is strictly real positive under the separated stationary and moving-field tests. -/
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


theorem neutral_scalar (a₀ : Receipts v u z₀) (c : Residuals R₁ M₁ M₂ m₁ ξ z₀) :
    (signal p z₁:ℂ) = ξ * (profiles S (3^p.j):ℂ) ∧
    0 < v.price / profiles S (3^p.j) ∧
    v.price / profiles S (3^p.j) ≤ ξ.re ∧ ξ.re ≤ u.cap / profiles S (3^p.j) ∧ ξ.im = 0 := by
  have r := scalar_read z₁ (hold s a₀.upper a₀.moves) p c
  have h := amplitude_bounds s z₁ a₀.lower a₀.upper a₀.moves
  have g := profiles_positive S (by positivity : 0 < 3^p.j)
  rw [←r,Complex.ofReal_re,Complex.ofReal_im]
  refine ⟨?_,h.1,h.2.1,h.2.2,rfl⟩
  rw [amplitude,←Complex.ofReal_mul,div_mul_cancel₀ _ g.ne']

#print axioms XuGap.MagneticGrid.Recovered.neutral_scalar

end XuGap.MagneticGrid.Recovered
end
