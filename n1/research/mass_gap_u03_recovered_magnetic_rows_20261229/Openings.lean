import Recovered.Detection
import Recovered.Fluctuation

/-! Use a forward comparison for a single pair and optional reverse comparisons for individual tests. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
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
variable {h₀ : C(PairBox,ℝ)} {v : Terms s.scale}


structure Forward (v : Terms t) (L : Micro S) where
  motion : Motion d S.n a
  width : ℕ
  rest : Config S.n → ℝ
  side : ℕ
  route : Chain L.side side
  final : Bond side S.n
  access : lowerOn final (ball S) v.lower
  pair : consistent t motion width v.β v.C rest L (route.step final) v.ρ v.θ

structure Reverse (v : Terms t) (L : Micro S) (a₀ : 0 ≤ h₀) where
  motion : Motion d S.n a
  width : ℕ
  rest : Config S.n → ℝ
  side : ℕ
  route : Chain L.side side
  final : Bond side S.n
  access : lowerOn final (region p S) v.lower
  check : inspected t motion width v.β v.C v.M rest L (route.step final)
    (weighed L a₀) v.σ v.η

theorem lower_select (s : Simultaneous x₀ f₁ f₂ ε S d a r J D e W) {v : Terms s.scale}
    (c : Forward v L) (p₀ : 0 < L.vac.integral) (e₀ : Even L.side) :
    v.price ≤ amount L (sightTest p) := by
  have h := (relative s v.gauge p₀ (last_visit p L c.route c.access)
    v.enough v.pos v.first c.pair).2
  have j := amount_pair e₀ (unit_continuous (3^p.j) 0) (unit_continuous (3^p.j) Real.pi)
  rw [normalized_probes _ e₀,Complex.ofReal_inj] at j
  exact h.trans_eq j

theorem upper_select (s : Simultaneous x₀ f₁ f₂ ε S d a r J D e W) {v : Terms s.scale}
    {a₀ : 0 ≤ h₀} (c : Reverse v L a₀) (p₀ : 0 < L.vac.integral) :
    amount L h₀ ≤ v.cap := by
  rw [←weighed_amount L a₀]
  exact reverse_relative s v.gauge v.size p₀ (last_floor c.route c.access _)
    v.enough' v.pos v.last c.check

def opened (v : Terms t) (z : SectorLimits F I) :=
  ∃ᶠ u in inOrder, Nonempty (Forward v (z.stage u))

def locallyPriced (t : Scale p S d a r J D e W) (z : SectorLimits F I) (a₀ : 0 ≤ h₀) :=
  ∃ v : Terms t, ∃ᶠ u in inOrder, Nonempty (Reverse v (z.stage u) a₀)

theorem reverse_often (s : Simultaneous x₀ f₁ f₂ ε S d a r J D e W)
    {a₀ : 0 ≤ h₀} (c : locallyPriced s.scale z₀ a₀) :
    ∃ A : ℝ, ∃ᶠ u in inOrder, amount (z₀.stage u) h₀ ≤ A := by
  obtain ⟨v,h⟩ := c
  refine ⟨v.cap,(h.and_eventually (sector_admitted z₀)).mono ?_⟩
  rintro u ⟨⟨j⟩,q⟩
  exact upper_select s j q.1

#print axioms XuGap.MagneticGrid.Recovered.Forward
#print axioms XuGap.MagneticGrid.Recovered.Reverse
#print axioms XuGap.MagneticGrid.Recovered.lower_select
#print axioms XuGap.MagneticGrid.Recovered.upper_select
#print axioms XuGap.MagneticGrid.Recovered.opened
#print axioms XuGap.MagneticGrid.Recovered.locallyPriced
#print axioms XuGap.MagneticGrid.Recovered.reverse_often

end XuGap.MagneticGrid.Recovered
end
