import TimeForms.TwoBlocks

/-! Uniform control of the diagonal at every nonnegative real time. -/
noncomputable section
namespace TimeForms
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact
open LatticeDag.Exchange PairedWords BoundaryWords LatticeMove
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {V : Label} {w : Word}
open LatticeDag.Symmetry LatticeDag.OneMap
variable {R : Renormalization tr} {y : ℕ → ℕ → Label → Test → ℂ}
variable {u v : Word} {p c : ℕ → ℕ} {B : ℕ → Schwinger} {S : Schwinger}
variable {G : Set Label}
open MassBridge
variable {o : FieldNodes.Ops} {P : FieldNodes.Points}
variable {σ : Trajectory} {T : Renormalization σ} {s t M : ℝ}
variable {K : Set ℝ} {f : Fin k → Test} {A : Fin k → Label} {d : Fin k → ℝ}

theorem decompose_time {d t : ℝ} (hd : 0 < d) (ht : 0 ≤ t) :
    ∃ (s : ℝ) (k : ℕ), 0 ≤ s ∧ s ≤ d ∧ t = tick d s k := by
  let k := ⌊t/d⌋₊
  have a : (k:ℝ)*d ≤ t := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg ht hd.le))
  have b : t < ((k:ℝ)+1)*d := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  refine ⟨t-k*d,k,sub_nonneg.mpr a,by linarith,?_⟩
  rw [tick,sub_add_cancel]

theorem Reads.diagonal (r : Reads D S) (g : Grid D) (h : FaceInputs D)
    (a : FieldNodes.PointClauses S P o) (e : FieldNodes.Positive w) :
    ∃ C : ℝ, ∀ t ≥ 0, (FieldNodes.val S (front D w t)).re ≤ C := by
  obtain ⟨M,hp,ar⟩ := radius_of e.1
  obtain ⟨q,hq,_⟩ := g.cells (M + D.a₀ + 1)
  have b (s : ℝ) (hs : s ∈ Set.Icc 0 D.a₀) :
      FieldNodes.Ordered (pushed (-s) (reflW D.θ 0 w) ++ pushed s w) := by
    rw [← pushed_reflect]
    exact front_ordered D e hs.1
  have c (s : ℝ) (hs : s ∈ Set.Icc (q*D.a₀-D.a₀) (q*D.a₀)) :
      FieldNodes.Ordered (pushed (-s) w ++ pushed s (reflW D.θ 0 w)) :=
    back_ordered D e.1 ar (by linarith [hs.1])
  obtain ⟨C,u⟩ := blocks_bound a isCompact_Icc (reflect_ordered D e.1) e.1 b
  obtain ⟨E,v⟩ := blocks_bound a isCompact_Icc e.1 (reflect_ordered D e.1) c
  refine ⟨max C E,fun t ht => ?_⟩
  obtain ⟨s,k,hs,hu,rfl⟩ := decompose_time g.pos ht
  apply (r.endpoint g h e ar hp hq.le hs hu k).trans
  refine max_le_max ((Complex.re_le_norm _).trans ?_) ((Complex.re_le_norm _).trans ?_)
  · rw [front,doubled,pushed_reflect]
    exact u s ⟨hs,hu⟩
  exact v _ ⟨by linarith,by linarith⟩

#print axioms TimeForms.decompose_time
#print axioms TimeForms.Reads.diagonal

end TimeForms
end
