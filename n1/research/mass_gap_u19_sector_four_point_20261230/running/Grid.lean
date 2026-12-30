import SectorRunning.Observations
import SectorFourth.Finite

/-! Successive eventual bounds on the actual cutoff and period values. -/
noncomputable section
namespace SectorRunning
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
open SectorFourth
open scoped Classical
variable {M : Mixture}
variable {P : Programme} {tr tr' : Trajectory} {R : Renormalization tr} {R' : Renormalization tr'}

def Probe.values (u : Probe) (S : Schwinger) : ℂ × ℝ := (u.first S, u.second S)

def aim (j : Index) : ℂ × ℝ := (expected j, ‖expected j‖^2)

def Grid (s : Selection R) (B : Batch M) : Prop :=
  ∀ (j : Index) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, ∀ᶠ i in atTop, ∀ᶠ N in atTop,
    dist ((B.sample n j).values (regulated s i N)) (aim j) ≤ ε

theorem Probe.limits (u : Probe) (s : Selection R) :
    ∃ x : ℕ → ℂ × ℝ,
      (∀ᶠ i in atTop, Tendsto (fun N => u.values (regulated s i N)) atTop (𝓝 (x i))) ∧
      Tendsto x atTop (𝓝 (u.values s.S)) := by
  obtain ⟨box,h⟩ := s.limit
  obtain ⟨ha,hb⟩ := h 2 ![u.v,u.w] u.P.f u.P.time
  obtain ⟨hc,hd⟩ := h 4 (twice u.v u.w) u.P.doubled u.P.full
  refine ⟨fun n => u.values (box n),?_,
    hb.prodMk_nhds ((Complex.continuous_re.tendsto _).comp hd)⟩
  filter_upwards [ha,hc] with i hx hy
  exact hx.prodMk_nhds ((Complex.continuous_re.tendsto _).comp hy)

theorem Probe.le (u : Probe) (s : Selection R) {c : ℂ × ℝ} {e : ℝ}
    (h : ∀ᶠ i in atTop, ∀ᶠ N in atTop, dist (u.values (regulated s i N)) c ≤ e) :
    dist (u.values s.S) c ≤ e := by
  obtain ⟨x,hi,hs⟩ := u.limits s
  apply le_of_tendsto (hs.dist tendsto_const_nhds)
  filter_upwards [h,hi] with i hb hl
  exact le_of_tendsto (hl.dist tendsto_const_nhds) hb

#print axioms SectorRunning.Probe.values
#print axioms SectorRunning.aim
#print axioms SectorRunning.Grid
#print axioms SectorRunning.Probe.limits
#print axioms SectorRunning.Probe.le

end SectorRunning
end
