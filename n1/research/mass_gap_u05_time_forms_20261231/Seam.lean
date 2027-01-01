import TimeForms.Moves

/-! The two endpoint blocks can be translated in opposite directions one full period apart. -/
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

theorem shifted_seam (R : Renormalization tr) (N : ℕ) (d : ℤ) (hu : box tr i u) (hv : box tr i v)
    (hu' : box tr i (stepWord (latticeVec tr N (ray (d + tr.size i N))) u))
    (hv' : box tr i (stepWord (latticeVec tr N (ray d)) v)) :
    corrAO R i N (stepWord (latticeVec tr N (ray (d + tr.size i N))) u ++
      stepWord (latticeVec tr N (ray d)) v) = corrAO R i N (v ++ u) := by
  have h (w w' : Word) : seqProduct R i N (w ++ w') =
      fun U => seqProduct R i N w U * seqProduct R i N w' U := by
    simp only [seqProduct,List.map_append,List.prod_append]
    rfl
  rw [seq_read,seq_read,h,h]
  refine Eq.trans ?_ (seam_expect _ _ d (seqProduct R i N u) (seqProduct R i N v))
  congr 1
  funext U
  rw [step_product R N _ hu hu' U,step_product R N _ hv hv' U]

#print axioms TimeForms.shifted_seam

end TimeForms
end
