import SectorGap.MovingProbes
import SectorGap.CutoffProbe

/-!
# From only finite witnesses to the growth and sign tests

Each cutoff has a finite grid on the lower strip. There is no
uniform rate in the period, the mesh order or the ratio floor.
The large-period threshold must be chosen before all three.
-/

noncomputable section
open Set Filter Topology LatticeGap LatticeDag.Energy
namespace SectorGap.FiniteCell
open ZeroGrid EnergyGrid FromMoments BareRunning.Schedule

variable {s : BareRunning.Schedule} {L : Listing s.drive} {i N I : ℕ}
  {d : Cost} {x H e K W ε : ℝ}

theorem speed_one (s : BareRunning.Schedule) {x : ℝ} (hx : 0 < x) (i N : ℕ) :
    ChargeCalibration.speed s.family x i N = 1 := by
  have h : HasDerivAt (fun y : ℝ => (s.family.tr y).β i N) 1 x := by
    refine ((hasDerivAt_id x).const_add (s.base N)).congr_of_eventuallyEq ?_
    filter_upwards [Ici_mem_nhds hx] with y hy
    exact s.at_real i N hy
  exact h.deriv

def OnGrid (L : Listing s.drive) (d : Cost) (K W ε : ℝ) (I i : ℕ) : Prop :=
  ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧ ∀ γ > 0, ∀ᶠ N in atTop, ∀ k ≤ m N,
    let y := node 0 s.cost (m N) (k+1)
    Real.exp (-(vol s.family i * K)) ≤ L.sizeA i N y →
    γ ≤ Listing.rawRatio s.family i N y → Probe d W ε I s.family y i N

def price (η K : ℝ) := Real.exp (η*K/2)

def Samples (L : Listing s.drive) : Prop :=
  ∀ η > 0, ∃ d : Cost, ∀ K ≥ 0, ∀ ε > 0, ∃ I : ℕ,
    ∀ i > 0, OnGrid L d K (price η K) ε I i

/-- Apply a closed upper bound on the measured energy, after passing
to a mesh that follows the target coupling. -/
theorem OnGrid.pass (h : OnGrid L d K W ε I i) (rel : L.Relative)
    (u : Reached L i x H e) (lo : x ≤ s.cost) (margin : H < K)
    {F : ℝ → ℝ} {B : ℝ} (cf : Continuous F)
    (bound : ∀ y N, 0 < y → 0 < ChargeCalibration.rat (s.family.tr y) i N →
      Probe d W ε I s.family y i N → F (energy (s.family.tr y) i N) ≤ B) :
    F e ≤ B := by
  obtain ⟨m,hm,run⟩ := h
  obtain ⟨k,hk,t⟩ := right_follow (l := 0) (r := s.cost) (x := x) ⟨u.1.1,lo⟩ m hm
  let y := fun N => node 0 s.cost (m N) (k N+1)
  have loc (N : ℕ) : y N ∈ Ioc 0 s.cost := right_in s.cost_pos (hk N)
  obtain ⟨c,hc,r,hr,a,p,v⟩ := moving_probes rel u y loc t
  have a₀ := Real.exp_lt_exp.mpr
    (neg_lt_neg (mul_lt_mul_of_pos_left margin (vol_pos s.family i)))
  refine le_of_tendsto ((cf.tendsto _).comp v) ?_
  filter_upwards [hc.tendsto_atTop.eventually (run _ (half_pos hr)),
    a.eventually (Ioi_mem_nhds a₀),p.eventually (Ioi_mem_nhds (half_lt_self hr))] with j b z rj
  have q : r/2 < Listing.rawRatio s.family i (c j) (y (c j)) := rj
  have a' : Real.exp (-(vol s.family i * K)) ≤ L.sizeA i (c j) (y (c j)) :=
    le_of_lt z
  exact bound _ _ (loc _).1 ((half_pos hr).trans q) (b _ (hk _) a' q.le)

end SectorGap.FiniteCell

#print axioms SectorGap.FiniteCell.speed_one
#print axioms SectorGap.FiniteCell.OnGrid.pass
