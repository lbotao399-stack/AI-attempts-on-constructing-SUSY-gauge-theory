import MassBridge.Insertion

/-! The actual ordered kernel has linear paired rows because the reversed reflected label map is antilinear. -/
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

def kernel (D : Notes tr) (i : ℕ) (μ : Fin 4) (N : ℕ) (u v : Word) :=
  corrAO (restore D) i N (doubled D μ u v)

theorem kernel_right (D : Notes tr) (i N : ℕ) (μ : Fin 4)
    (w u v : Word) (x : Label) (φ : Test) :
    kernel D i μ N w (u ++ (x,φ) :: v) =
      corrAO (restore D) i N ((reflW D.θ μ w ++ u) ++ (x,φ) :: v) := by
  rw [kernel,doubled,List.append_assoc]

theorem kernel_left (D : Notes tr) (i N : ℕ) (μ : Fin 4)
    (w u v : Word) (x : Label) (φ : Test) :
    kernel D i μ N (u ++ (x,φ) :: v) w =
      corrAO (restore D) i N
        (reflW D.θ μ v ++ (D.θ μ x,reflT μ φ) :: (reflW D.θ μ u ++ w)) := by
  simp only [kernel,doubled,reflW,reflM,List.map_append,List.map_cons,
    List.reverse_append,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append]

theorem row_add (h : ∀ μ V, D.θ μ V = lrefl (μ-1) V)
    (i : ℕ) (μ : Fin 4) (u v : Word) (x y : Label) (φ : Test) :
    rowPair (kernel D i μ) (u ++ (x+y,φ) :: v) =
      rowPair (kernel D i μ) (u ++ (x,φ) :: v) +
      rowPair (kernel D i μ) (u ++ (y,φ) :: v) := by
  refine Prod.ext (funext fun N => funext fun z => ?_) (funext fun N => funext fun z => ?_)
  · simp only [rowPair,Prod.fst_add,Pi.add_apply,kernel_right,corr_at_add]
  · simp only [rowPair,Prod.snd_add,Pi.add_apply,kernel_left,h,map_add,corr_at_add,star_add]

theorem row_smul (h : ∀ μ V, D.θ μ V = lrefl (μ-1) V)
    (i : ℕ) (μ : Fin 4) (u v : Word) (s : ℂ) (x : Label) (φ : Test) :
    rowPair (kernel D i μ) (u ++ (s • x,φ) :: v) =
      s • rowPair (kernel D i μ) (u ++ (x,φ) :: v) := by
  refine Prod.ext (funext fun N => funext fun z => ?_) (funext fun N => funext fun z => ?_)
  · simp only [rowPair,Prod.smul_fst,Pi.smul_apply,smul_eq_mul,kernel_right,corr_at_smul]
  · simp only [rowPair,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,kernel_left,h,
      map_smulₛₗ,starRingEnd_apply,corr_at_smul,star_mul,star_star]
    exact mul_comm _ _

#print axioms MassBridge.kernel
#print axioms MassBridge.kernel_right
#print axioms MassBridge.kernel_left
#print axioms MassBridge.row_add
#print axioms MassBridge.row_smul

end MassBridge
end
