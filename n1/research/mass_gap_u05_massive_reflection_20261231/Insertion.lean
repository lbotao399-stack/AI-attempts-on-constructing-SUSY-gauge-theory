import MassBridge.Spanning

/-! Linearity at one position in a word, with the actual scalar and all surrounding insertions retained. -/
noncomputable section
namespace MassBridge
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
variable {u v q : Word} {A : Set Label} {x y' : Label} {s : ℂ} {φ : Test}

def seqProduct (R : Renormalization tr) (i N : ℕ) (w : Word) :=
  (w.map fun p => fieldAO R i N p.1 p.2).prod

theorem seq_good (R : Renormalization tr) (i N : ℕ) (w : Word) :
    seqProduct R i N w ∈ Compact.Good (tr.size i N) := by
  refine good_list _ ?_
  intro P h
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
  exact good_fieldAO R i N _ _

theorem seq_read (R : Renormalization tr) (i N : ℕ) (w : Word) :
    corrAO R i N w = expect (tr.β i N) (tr.m i N) (seqProduct R i N w) := by
  unfold corrAO seqProduct
  congr 1
  funext U
  refine Eq.trans ?_ (map_list_prod
    (Pi.evalRingHom (fun _ : Config (tr.size i N) => Obs (tr.size i N)) U) _).symm
  rw [List.map_map]
  rfl

theorem seq_at (R : Renormalization tr) (i N : ℕ) (u v : Word) (x : Label) (φ : Test) :
    seqProduct R i N (u ++ (x,φ) :: v) =
      seqProduct R i N u * (fieldAO R i N x φ * seqProduct R i N v) := by
  simp only [seqProduct,List.map_append,List.map_cons,List.prod_append,List.prod_cons]

theorem corr_at_add (R : Renormalization tr) (i N : ℕ) (u v : Word) (x y : Label) (φ : Test) :
    corrAO R i N (u ++ (x+y,φ) :: v) =
      corrAO R i N (u ++ (x,φ) :: v) + corrAO R i N (u ++ (y,φ) :: v) := by
  simp only [seq_read,seq_at,fieldAO_add,add_mul,mul_add]
  exact expect_add _ _
    (good_mul (seq_good _ _ _ _) (good_mul (good_fieldAO _ _ _ _ _) (seq_good _ _ _ _)))
    (good_mul (seq_good _ _ _ _) (good_mul (good_fieldAO _ _ _ _ _) (seq_good _ _ _ _)))

theorem corr_at_smul (R : Renormalization tr) (i N : ℕ) (u v : Word) (c : ℂ)
    (x : Label) (φ : Test) :
    corrAO R i N (u ++ (c • x,φ) :: v) = c * corrAO R i N (u ++ (x,φ) :: v) := by
  simp only [seq_read,seq_at,fieldAO_smul,smul_mul_assoc,mul_smul_comm,expect_smul]

#print axioms MassBridge.seqProduct
#print axioms MassBridge.seq_good
#print axioms MassBridge.seq_read
#print axioms MassBridge.seq_at
#print axioms MassBridge.corr_at_add
#print axioms MassBridge.corr_at_smul

end MassBridge
end
