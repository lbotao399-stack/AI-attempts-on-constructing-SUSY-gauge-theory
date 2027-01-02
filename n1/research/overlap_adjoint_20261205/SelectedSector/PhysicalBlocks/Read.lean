import PhysicalBlocks.Norm

/-! Read iterated Fréchet derivatives of the Euclidean color operator through its linear entries. -/
namespace XuGap.PhysicalBlocks
noncomputable section
open scoped BigOperators

open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator ContDiff
open ColumnWeights (Precision Endpoints)
open WeightedWindows (Both)
open WindowJets (Bounds Geometry)
open WickJets (priced)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} {u : E} {k N : ℕ} {t D ρ P T : ℝ}
    {τ : X → ℝ} {d : X → X → ℝ}
    {U V : E → Matrix (X × Fin 3) (X × Fin 3) ℝ}
    {a b : E → X × Fin 3 → ℝ}

def block (U : E → Matrix (X × Fin 3) (X × Fin 3) ℝ) (x y : X) (w : E) :
    Matrix (Fin 3) (Fin 3) ℝ := (U w).submatrix (Prod.mk x) (Prod.mk y)

def vector (a : E → X × Fin 3 → ℝ) (x : X) (w : E) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i => a w (x,i))

theorem smooth (x y : X)
    (h : ∀ i j, ContDiff ℝ N (fun w => U w (x,i) (y,j))) :
    ContDiff ℝ N (block U x y) := by
  have e : block U x y = fun w =>
      ∑ i : Fin 3, ∑ j : Fin 3, U w (x,i) (y,j) • Matrix.single i j (1 : ℝ) := by
    funext w
    simp only [Matrix.smul_single,smul_eq_mul,mul_one]
    exact Matrix.matrix_eq_sum_single _
  rw [e]
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ => (h i j).smul contDiff_const

theorem smooth_vector (x : X) (h : ∀ i, ContDiff ℝ N (fun w => a w (x,i))) :
    ContDiff ℝ N (vector a x) := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  exact L.contDiff.comp (contDiff_pi.mpr h)

theorem read (x y : X) (i j : Fin 3) (v : Fin k → E)
    (h : ContDiff ℝ N (block U x y)) (hk : k ≤ N) :
    iteratedFDeriv ℝ k (fun w => U w (x,i) (y,j)) u v =
      iteratedFDeriv ℝ k (block U x y) u v i j := by
  let L := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
  have e : (fun w => U w (x,i) (y,j)) = L ∘ block U x y := rfl
  rw [e,L.iteratedFDeriv_comp_left h.contDiffAt (by exact_mod_cast hk : (k : WithTop ℕ∞) ≤ N)]
  rfl

theorem read_vector (x : X) (i : Fin 3) (v : Fin k → E)
    (h : ContDiff ℝ N (vector a x)) (hk : k ≤ N) :
    iteratedFDeriv ℝ k (fun w => a w (x,i)) u v = iteratedFDeriv ℝ k (vector a x) u v i := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj 2 _ i
  have e : (fun w => a w (x,i)) = L ∘ vector a x := rfl
  rw [e,L.iteratedFDeriv_comp_left h.contDiffAt (by exact_mod_cast hk : (k : WithTop ℕ∞) ≤ N)]
  rfl

end
end XuGap.PhysicalBlocks
#print axioms XuGap.PhysicalBlocks.block
#print axioms XuGap.PhysicalBlocks.vector
#print axioms XuGap.PhysicalBlocks.smooth
#print axioms XuGap.PhysicalBlocks.smooth_vector
#print axioms XuGap.PhysicalBlocks.read
#print axioms XuGap.PhysicalBlocks.read_vector
