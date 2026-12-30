import Recovered.Assembly
import Recovered.Directions

/-! Refine the same cutoff and period indices, preserving all limits already taken on those indices. -/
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


def refineIndex (z : SectorLimits F I) (t : ℕ × ℕ) := (z.ψ t.1,z.φ t.2)

theorem refinement (z : SectorLimits F I) : Tendsto (refineIndex z) inOrder inOrder := by
  intro V g
  refine mem_curry_iff.mpr ?_
  have e : ∀ᶠ i in atTop, ∀ᶠ j in atTop, (i,j) ∈ V := g
  filter_upwards [z.large.tendsto_atTop.eventually e] with i q
  exact z.fine.tendsto_atTop.eventually q

theorem keep_limit (z : SectorLimits F I) {X : Type*} [TopologicalSpace X]
    {f : ℕ × ℕ → X} {x : X} (h : Tendsto f inOrder (𝓝 x)) :
    Tendsto (fun t => f (refineIndex z t)) inOrder (𝓝 x) :=
  h.comp (refinement z)

def physicalAt (z : SectorLimits F I) (t : ℕ × ℕ) :=
  F.physical (I (z.ψ t.1)) (z.φ t.2)

theorem joint_geometry (z : SectorLimits F I) (l : StrictMono I) :
    Tendsto (fun t => (z.stage t).spacing) inOrder (𝓝 0) ∧
    Tendsto (fun t => ((physicalAt z t).geometry.n:ℝ) * (physicalAt z t).spacing) inOrder atTop ∧
    ∀ t, (z.stage t).spacing = (physicalAt z t).spacing ∧
      (z.stage t).β = (physicalAt z t).beta ∧
      (z.stage t).running = (F.L:ℝ)^(3*F.N (z.φ t.2)) / ∏ i, F.wave (I (z.ψ t.1)) (z.φ t.2) i ∧
      (z.stage t).u / (S.n:ℝ)^4 =
        F.u (I (z.ψ t.1)) (z.φ t.2) / (F.terminal (I (z.ψ t.1)):ℝ)^4 := by
  have u := sector_geometry z l
  refine ⟨u.1,?_,fun t => ⟨rfl,rfl,rfl,common_density _ _ _⟩⟩
  simp only [physicalAt,physical_side]
  exact u.2

theorem select_both (F : Boxes S) (I : ℕ → ℕ) :
    ∃ z : SectorLimits F I, Nonempty (ShellSelection (R:=fun _ => 1)
      (fun _ => zero_lt_one) z) :=
  select_track (R:=fun _ => 1) (fun _ => zero_lt_one) F I

#print axioms XuGap.MagneticGrid.Recovered.refineIndex
#print axioms XuGap.MagneticGrid.Recovered.refinement
#print axioms XuGap.MagneticGrid.Recovered.keep_limit
#print axioms XuGap.MagneticGrid.Recovered.physicalAt
#print axioms XuGap.MagneticGrid.Recovered.joint_geometry
#print axioms XuGap.MagneticGrid.Recovered.select_both

end XuGap.MagneticGrid.Recovered
end
