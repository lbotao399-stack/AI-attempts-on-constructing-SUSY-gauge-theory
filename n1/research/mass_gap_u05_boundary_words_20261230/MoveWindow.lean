import BoundaryWords.Translated
import BoundaryWords.ReadSize

/-! For a fixed finite number of half-step moves the test supports stay away from the finite-volume boundary on all sufficiently fine lattices. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open LatticeMove PairedWords ThermalWords
variable {tr : Trajectory} {μ : Fin 4} {i N k j d : ℕ}
variable {x v : E4} {φ ψ : Test} {r a : ℝ}
variable {γ : List (Fin 4)} {T : Finset (List (Fin 4))}
variable {M : ℕ → ℝ} {D : Notes tr} {z : Constants}
variable {K : Label → ℕ} {V : Label} {w p q : Word}
variable {A B L : SeriesWord} {u : ShiftedMark} {b e : ℕ}
variable {δ : ℝ}

theorem shift_box (h : Inside tr i δ w) (g : ‖v‖ < δ) (p : Mark) (hp : p ∈ w) :
    InBox tr i (shiftT v p.2) := by
  intro x hx ν
  have f := h p hp _ (shiftT_supp hx) ν
  have b : |v ν| < δ := by simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le v ν).trans_lt g
  rw [PiLp.sub_apply] at f
  have e : |x ν| ≤ |x ν - v ν| + |v ν| := by
    simpa only [sub_add_cancel] using abs_add_le (x ν - v ν) (v ν)
  linarith

theorem moved_boxes (μ : Fin 4) (hd : 0 < δ) (h : Inside tr i δ w) (j : ℕ) :
    ∀ᶠ N in atTop, ∀ p ∈ w, InBox tr i (shiftT (j • PairedWords.delta tr μ N) p.2) := by
  have q : Tendsto (fun N => j • PairedWords.delta tr μ N) atTop (𝓝 0) := by
    simpa using (delta_limit tr μ).const_smul j
  exact (q.eventually (Metric.ball_mem_nhds _ hd)).mono fun N e =>
    shift_box h (by simpa [Metric.mem_ball] using e)

theorem shift_step (v : E4) (j : ℕ) (φ : Test) :
    shiftT (2 • v) (shiftT (j • v) φ) = shiftT ((j+2) • v) φ := by
  rw [successive_shifts,add_comm,add_smul]

theorem twice_word (v : E4) (j : ℕ) (w : Word) :
    shiftList (2 • v) (shiftList (j • v) w) = shiftList ((j+2) • v) w := by
  simp only [shiftList,List.map_map]
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp_apply,shiftM,shift_step]

#print axioms BoundaryWords.shift_box
#print axioms BoundaryWords.moved_boxes
#print axioms BoundaryWords.shift_step
#print axioms BoundaryWords.twice_word

end BoundaryWords
end
