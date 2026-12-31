import OriginalFields.Products

/-! Match the two matrix entries of every row at every cutoff. -/
noncomputable section
namespace OriginalFields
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
open TimeForms
variable {σ : Trajectory} {T : Renormalization σ} {s t M : ℝ}
variable {𝓐 : Finset Label} {z₀ : MassLift.Scalar}

def plainKernel (D : Notes tr) (i : ℕ) (μ : Fin 4) (N : ℕ) (u v : Word) :=
  Xi.corrA D.R i N (doubled D μ u v)

theorem plainKernel_right (D : Notes tr) (i N : ℕ) (μ : Fin 4)
    (w u v : Word) (x : Label) (φ : Test) :
    plainKernel D i μ N w (u ++ (x,φ) :: v) =
      Xi.corrA D.R i N ((reflW D.θ μ w ++ u) ++ (x,φ) :: v) := by
  rw [plainKernel,doubled,List.append_assoc]

theorem plainKernel_left (D : Notes tr) (i N : ℕ) (μ : Fin 4)
    (w u v : Word) (x : Label) (φ : Test) :
    plainKernel D i μ N (u ++ (x,φ) :: v) w =
      Xi.corrA D.R i N
        (reflW D.θ μ v ++ (D.θ μ x,reflT μ φ) :: (reflW D.θ μ u ++ w)) := by
  simp only [plainKernel,doubled,reflW,reflM,List.map_append,List.map_cons,
    List.reverse_append,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append]

theorem pair_add (h : ∀ μ V, D.θ μ V = lrefl (μ-1) V)
    (i : ℕ) (μ : Fin 4) (u v : Word) (x y : Label) (φ : Test) :
    rowPair (plainKernel D i μ) (u ++ (x+y,φ) :: v) =
      rowPair (plainKernel D i μ) (u ++ (x,φ) :: v) +
      rowPair (plainKernel D i μ) (u ++ (y,φ) :: v) := by
  refine Prod.ext (funext fun N => funext fun z => ?_) (funext fun N => funext fun z => ?_)
  · simp only [rowPair,Prod.fst_add,Pi.add_apply,plainKernel_right,plain_corr_add]
  · simp only [rowPair,Prod.snd_add,Pi.add_apply,plainKernel_left,h,map_add,plain_corr_add,star_add]

theorem pair_smul (h : ∀ μ V, D.θ μ V = lrefl (μ-1) V)
    (i : ℕ) (μ : Fin 4) (u v : Word) (s : ℂ) (x : Label) (φ : Test) :
    rowPair (plainKernel D i μ) (u ++ (s • x,φ) :: v) =
      s • rowPair (plainKernel D i μ) (u ++ (x,φ) :: v) := by
  refine Prod.ext (funext fun N => funext fun z => ?_) (funext fun N => funext fun z => ?_)
  · simp only [rowPair,Prod.smul_fst,Pi.smul_apply,smul_eq_mul,plainKernel_right,plain_corr_smul]
  · simp only [rowPair,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,plainKernel_left,h,
      map_smulₛₗ,starRingEnd_apply,plain_corr_smul,star_mul,star_star]
    exact mul_comm _ _

def plainMatrix (D : Notes tr) (i N : ℕ) (μ : Fin 4) (W : Fin k → Word) :=
  fun x y => plainKernel D i μ N (W x) (W y)

#print axioms OriginalFields.plainKernel
#print axioms OriginalFields.plainKernel_right
#print axioms OriginalFields.plainKernel_left
#print axioms OriginalFields.pair_add
#print axioms OriginalFields.pair_smul
#print axioms OriginalFields.plainMatrix

end OriginalFields
end
