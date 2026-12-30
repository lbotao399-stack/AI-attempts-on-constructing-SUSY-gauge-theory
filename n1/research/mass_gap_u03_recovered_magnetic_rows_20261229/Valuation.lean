import Recovered.Return
import Recovered.ScalarRead

/-! Uniform two-sided pricing for all normalized separated readings with just one two-way test. -/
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


theorem amplitude_bounds (a₀ : opened v z₀) (b : revisited u z₀)
    (c : translations z₀ (onReturn u z₀)) :
    0 < v.price / profiles S (3^p.j) ∧
    v.price / profiles S (3^p.j) ≤ amplitude z₁ p ∧
    amplitude z₁ p ≤ u.cap / profiles S (3^p.j) := by
  let H := hold s b c
  have j := one_suffices H z₁
  have k := signal_lower s a₀ j
  have r := profiles_positive S (by positivity : 0 < 3^p.j)
  letI := H.live
  have q : signal p z₁ ≤ u.cap :=
    le_of_tendsto (((wind p).arrive z₁ j).mono_left H.fine) H.bound
  exact ⟨div_pos v.price_pos r,div_le_div_of_nonneg_right k r.le,
    div_le_div_of_nonneg_right q r.le⟩

theorem both_units (a₀ : opened v z₀) (b : revisited u z₀)
    (c : translations z₀ (onReturn u z₀)) :
    0 < amplitude z₁ p ∧
    ∀ (f g : MagCoord → ℝ), Continuous f → Continuous g → isPeriodic f → isPeriodic g →
      tsupport f ×ˢ tsupport g ⊆ offPeriods →
      Tendsto (fun t => normalizedMass (z₀.stage t) f g) inOrder
        (𝓝 ((amplitude z₁ p * (profileMass S f * profileMass S g):ℝ):ℂ)) := by
  have y := amplitude_bounds s z₁ a₀ b c
  refine ⟨y.1.trans_le y.2.1,fun f g cf cg pf pg e₀ => ?_⟩
  exact (fixed_signed z₁ (hold s b c) p e₀ cf cg pf pg).congr
    fun t => (normalized_mass _ (fixed_even _ _ _) f g).symm

theorem independence (H : Holding z₀) (p q : PatchChoice) : amplitude z₁ p = amplitude z₁ q := by
  have y := identified z₁ (wind p) H q
  have k : (wind p).mass S = profiles S (3^p.j) := winding_mass _ _
  rw [k] at y
  exact (div_eq_iff (profiles_positive S (by positivity : 0 < 3^p.j)).ne').mpr y

#print axioms XuGap.MagneticGrid.Recovered.amplitude_bounds
#print axioms XuGap.MagneticGrid.Recovered.both_units
#print axioms XuGap.MagneticGrid.Recovered.independence

end XuGap.MagneticGrid.Recovered
end
