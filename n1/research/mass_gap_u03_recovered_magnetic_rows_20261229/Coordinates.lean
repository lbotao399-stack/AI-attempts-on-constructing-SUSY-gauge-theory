import Recovered.Openings

/-! Fine local assumptions suffice separately. There is no common upper bound over the test family. -/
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


def smoothCosts (t : Scale p S d a r J D e W) (z : SectorLimits F I) (ρ : ℝ) :=
  ∀ (x y : MagCoord) (δ : ℝ), 0 < δ → δ < ρ → δ < 1/2 →
    tsupport (cellBump δ x) ×ˢ tsupport (cellBump δ y) ⊆ offPeriods →
      locallyPriced t z (bump_positive x y δ)

theorem capped_bumps (s : Simultaneous x₀ f₁ f₂ ε S d a r J D e W)
    (u : smoothCosts s.scale z₀ ρ) : admitsBumps z₀ ρ := by
  intro x y δ r b k g j
  obtain ⟨c,e⟩ := reverse_often s (u x y δ r b k g)
  obtain ⟨t,h,a⟩ := (e.and_eventually (j.eventually (eventually_gt_atTop c))).exists
  have d : Even (z₀.stage t).side := fixed_even _ _ _
  change c < (normalizedMass (z₀.stage t) (cellBump δ x) (cellBump δ y)).re at a
  rw [amount_pair d (cell_smooth _ _).continuous (cell_smooth _ _).continuous,
    Complex.ofReal_re] at a
  exact not_lt_of_ge h a

theorem sight_away (p : PatchChoice) : away (sightTest p) :=
  cut_product (unit_continuous _ _) (unit_continuous _ _) (spanning_away _)

theorem opened_often (s : Simultaneous x₀ f₁ f₂ ε S d a r J D e W)
    {v : Terms s.scale} (u : opened v z₀) :
    ∃ᶠ t in inOrder, v.price ≤ amount (z₀.stage t) (sightTest p) := by
  refine (u.and_eventually (sector_admitted z₀)).mono ?_
  rintro t ⟨⟨j⟩,b⟩
  exact lower_select s j b.1 b.2.2.2.2

def signal (p : PatchChoice) (Z : ShellSelection P z₀) :=
  ∫ x, sightTest p x ∂Z.exterior

theorem signal_lower (s : Simultaneous x₀ f₁ f₂ ε S d a r J D e W)
    {v : Terms s.scale} (u : opened v z₀) (b : Z.stays) :
    v.price ≤ signal p Z :=
  ge_of_tendsto_of_frequently (Z.test_limit b (sight_away _)) (opened_often s u)

theorem signal_limit (p : PatchChoice) (b : Z.stays) :
    Tendsto (fun t => normalizedMass (z₀.stage t) (unitProbe (3^p.j) 0)
      (unitProbe (3^p.j) Real.pi)) inOrder (𝓝 (signal p Z:ℂ)) :=
  Z.pair_limit b (unit_continuous _ _) (unit_continuous _ _) (spanning_away _)

#print axioms XuGap.MagneticGrid.Recovered.smoothCosts
#print axioms XuGap.MagneticGrid.Recovered.capped_bumps
#print axioms XuGap.MagneticGrid.Recovered.sight_away
#print axioms XuGap.MagneticGrid.Recovered.opened_often
#print axioms XuGap.MagneticGrid.Recovered.signal
#print axioms XuGap.MagneticGrid.Recovered.signal_lower
#print axioms XuGap.MagneticGrid.Recovered.signal_limit

end XuGap.MagneticGrid.Recovered
end
