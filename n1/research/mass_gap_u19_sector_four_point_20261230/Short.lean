import SectorFourth.Finite

/-! A finite-volume comparison at fixed separation and fixed smooth profile. -/
noncomputable section
namespace SectorFourth
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
variable {P : Programme}
variable {M : Mixture} {tr : Trajectory} {R : Renormalization tr}

def GridLimit (s : Selection R) (p : ℕ → Packet M) (c : Data) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ q in atTop, ∀ᶠ i in atTop, ∀ᶠ N in atTop,
    dist ((p q).observe (regulated s i N)) c ≤ ε

theorem grid_iff (s : Selection R) (p : ℕ → Packet M) (c : Data) :
    GridLimit s p c ↔ Tendsto (fun q => (p q).observe s.S) atTop (𝓝 c) := by
  constructor
  · intro h
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [h (ε/2) (by positivity)] with q hq
    exact (finite_bound s (p q) hq).trans_lt (half_lt_self hε)
  · intro h ε hε
    filter_upwards [Metric.tendsto_nhds.mp h ε hε] with q hq
    obtain ⟨x,hx,hs⟩ := two_limits s (p q)
    filter_upwards [hx, (hs.dist tendsto_const_nhds).eventually (gt_mem_nhds hq)] with i hi he
    filter_upwards [(hi.dist tendsto_const_nhds).eventually (gt_mem_nhds he)] with N hN
    exact hN.le

def ShortDistanceInput (P : Programme) : Prop :=
  ∀ s, EnergyZero (P.limit s).T → ∀ n : ℕ, ∃ b : Bumps n,
    ∀ k, ∃ p : ℕ → Packet (P.limit s), GridLimit s p (b.means k)

#print axioms SectorFourth.GridLimit
#print axioms SectorFourth.grid_iff
#print axioms SectorFourth.ShortDistanceInput

end SectorFourth
end
