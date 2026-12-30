import Recovered.Valuation

/-! The forward and reverse receipts may use disjoint cofinal subsets of the same chosen stages. -/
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


structure Receipts (v u : Terms t) (z : SectorLimits F I) : Prop where
  lower : opened v z
  upper : revisited u z
  moves : translations z (onReturn u z)

structure SamePair (v : Terms t) (L : Micro S) where
  forward : Forward v L
  access : lowerOn forward.final (region p S) v.lower
  check : inspected t forward.motion forward.width v.β v.C v.M forward.rest L
    (forward.route.step forward.final) (L.pair (3^p.j)) v.σ v.η

def SamePair.reverse {v : Terms t} (h : SamePair v L) : Return v L :=
  ⟨h.forward.motion,h.forward.width,h.forward.rest,h.forward.side,
    h.forward.route,h.forward.final,h.access,h.check⟩

theorem same_pair (h : ∃ᶠ t in inOrder, Nonempty (SamePair v (z₀.stage t)))
    (c : translations z₀ inOrder) : Receipts v v z₀ :=
  ⟨h.mono fun _ e => e.map SamePair.forward,h.mono fun _ e => e.map SamePair.reverse,
    c.mono inf_le_left⟩

theorem along_order (r : ∀ᶠ i in atTop, ∀ᶠ j in atTop, Nonempty (SamePair v (F.fixed (I i) j)))
    (c : translations z₀ inOrder) : Receipts v v z₀ := by
  apply same_pair s _ c
  apply Eventually.frequently
  refine Filter.eventually_curry_iff.mpr ?_
  filter_upwards [z₀.large.tendsto_atTop.eventually r] with i e
  exact z₀.fine.tendsto_atTop.eventually e

#print axioms XuGap.MagneticGrid.Recovered.Receipts
#print axioms XuGap.MagneticGrid.Recovered.SamePair
#print axioms XuGap.MagneticGrid.Recovered.SamePair.reverse
#print axioms XuGap.MagneticGrid.Recovered.same_pair
#print axioms XuGap.MagneticGrid.Recovered.along_order

end XuGap.MagneticGrid.Recovered
end
