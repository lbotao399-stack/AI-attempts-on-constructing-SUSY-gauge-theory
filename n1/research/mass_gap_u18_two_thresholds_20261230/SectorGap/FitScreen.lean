import SectorGap.FitNormalize
import Mathlib.Topology.Instances.Matrix

/-!
# Scalar observations of d+1 rows on recurrent rectangles

There is no requirement to choose interpolating rows on the lattice.
All the quantities tested are continuous, even when the winning
determinant would change with the box.
-/

noncomputable section
namespace SectorGap.Fit
open Filter Topology Handoff

variable {I : Type*} {d : ℕ}

theorem gap_cont {Y : Type*} [TopologicalSpace Y] {b : Y → Fin d → Row d} {z : Y → Row d}
    (hb : Continuous b) (hz : Continuous z) :
    Continuous (fun y => gap (b y) (z y)) := by
  have M : Continuous (fun y => matrix (b y)) :=
    continuous_matrix fun i j => (continuous_apply j).comp ((continuous_apply i).comp hb).snd
  have m (i : Fin d) : Continuous (fun y => minor (b y) (z y) i) :=
    (continuous_apply i).comp (M.matrix_transpose.matrix_cramer hz.snd)
  exact (((M.matrix_det.mul hz.fst).sub (continuous_finset_sum _
    fun i _ => (m i).mul ((continuous_apply i).comp hb).fst)).norm).sub
      (M.matrix_det.norm.add (continuous_finset_sum _ fun i _ => (m i).norm))

theorem augment_cont (R : ℝ) (cost : I → ℝ) (j : I ⊕ Fin d) :
    Continuous (fun u : I → Row d => augment R cost u j) := by
  cases j with
  | inl i =>
    exact (continuous_const.mul (continuous_apply i).fst).prodMk
      (continuous_pi fun k => continuous_const.mul
        ((continuous_apply k).comp (continuous_apply i).snd))
  | inr k => exact continuous_const

def Screen (R : ℝ) (cost : I → ℝ) (f : stage → I → Row d) : Prop :=
  ∀ (a : Fin d → I ⊕ Fin d) (j : I ⊕ Fin d), ∀ ε > 0, Window.Cover fun i N =>
    gap (augment R cost (f (i,N)) ∘ a) (augment R cost (f (i,N)) j) ≤ ε

theorem screen_iff (R : ℝ) (cost : I → ℝ) {f : stage → I → Row d} {u : I → Row d}
    (h : Tendsto f tails (𝓝 u)) :
    Screen R cost f ↔ Compatible (augment R cost u) := by
  unfold Screen Compatible
  refine forall_congr' fun a => forall_congr' fun j => ?_
  let g (w : I → Row d) := gap (augment R cost w ∘ a) (augment R cost w j)
  have hc : Continuous g :=
    gap_cont (b := fun w => augment R cost w ∘ a)
      (continuous_pi fun i => augment_cont R cost (a i)) (augment_cont R cost j)
  have lim : Tendsto (fun p => g (f p)) tails (𝓝 (g u)) := (hc.tendsto u).comp h
  constructor
  · exact closed_limit (fun x ε : ℝ => x ≤ ε) (isClosed_le continuous_fst continuous_snd) lim
  · intro le ε hε
    apply Window.cover_of_eventual
    apply (tails_iff (p := fun p => g (f p) ≤ ε)).mp
    exact (lim.eventually_lt_const (lt_of_le_of_lt le hε)).mono fun _ b => b.le

#print axioms SectorGap.Fit.gap_cont
#print axioms SectorGap.Fit.augment_cont
#print axioms SectorGap.Fit.screen_iff
end SectorGap.Fit
