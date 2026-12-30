import SectorRunning.Grid

/-! The finite estimate is equivalent to the estimate on the selected Schwinger family. -/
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

theorem fits_iff (S : Schwinger) (B : Batch M) :
    Fits B S ↔ ∀ j, Tendsto (fun n => (B.sample n j).values S) atTop (𝓝 (aim j)) := by
  constructor
  · intro h j
    exact (h.1 j).prodMk_nhds (h.2 j)
  · exact fun h => ⟨fun j => (continuous_fst.tendsto _).comp (h j),
      fun j => (continuous_snd.tendsto _).comp (h j)⟩

theorem grid_iff_fits (s : Selection R) (B : Batch M) : Grid s B ↔ Fits B s.S := by
  rw [fits_iff]
  constructor
  · intro h j
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [h j (ε/2) (by positivity)] with n hn
    exact ((B.sample n j).le s hn).trans_lt (half_lt_self hε)
  · intro h j ε hε
    filter_upwards [Metric.tendsto_nhds.mp (h j) ε hε] with n hn
    obtain ⟨x,hx,hs⟩ := (B.sample n j).limits s
    filter_upwards [hx, (hs.dist tendsto_const_nhds).eventually (gt_mem_nhds hn)] with i hi he
    filter_upwards [(hi.dist tendsto_const_nhds).eventually (gt_mem_nhds he)] with N hN
    exact hN.le

theorem Probe.tie (h : P.Tie) (s : Selection P.R) (u : Probe) :
    u.values s.S = u.values (integrals (P.limit s)) := by
  unfold values first second
  rw [tie_integral h s (by decide : 2 ≠ 0) _ _ u.P.time,
    tie_integral h s (by decide : 4 ≠ 0) _ u.P.doubled u.P.full]

theorem Grid.transfer (h : P.Tie) {s : Selection P.R} {B : Batch (P.limit s)}
    (g : Grid s B) : Fits B (integrals (P.limit s)) := by
  rw [fits_iff]
  intro j
  have ht := (fits_iff _ _).mp ((grid_iff_fits s B).mp g) j
  simpa only [Probe.tie h s] using ht

#print axioms SectorRunning.fits_iff
#print axioms SectorRunning.grid_iff_fits
#print axioms SectorRunning.Probe.tie
#print axioms SectorRunning.Grid.transfer

end SectorRunning
end
