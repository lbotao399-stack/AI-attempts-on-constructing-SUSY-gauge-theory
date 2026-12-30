import MassLift.PositiveFamily

/-! Exact matrix after expanding both words at a fixed cutoff. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {D : Notes tr}
variable {i : ℕ} {μ : Fin 4} {δ : ℝ} {K : ℕ → Word → ℂ}

def expandedKernel (K : ℕ → Word → ℂ) (e : ℕ → Mark → ℂ) (N : ℕ) (w : Word) : ℂ :=
  expandWord (e N) w (K N)

theorem block_identity (D : Notes tr) (μ : Fin 4) (K : ℕ → Word → ℂ)
    (e : ℕ → Mark → ℂ) (N : ℕ) {n : ℕ} (w : Fin n → Word) (c : Fin n → ℂ) :
    (∑ j, ∑ k, star (c j) * c k * matrixWord D μ (expandedKernel K e) N (w j) (w k)) =
    ∑ j : Subrow w, ∑ k : Subrow w,
      partWeight w (fun r => star (c r)) (e N ∘ reflM D.θ μ) j *
      partWeight w c (e N) k * matrixWord D μ K N (partWord w j) (partWord w k) := by
  simp only [Fintype.sum_sigma,matrixWord,expandedKernel,expand_append,expand_refl,
    partWeight,partWord]
  apply Finset.sum_congr rfl
  intro j _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp only [expandWord,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro d _
  ring

/-- The change need only be bounded on each fixed positive test.
The two reflected scalar values can differ at every finite cutoff. -/
def Reflects (D : Notes tr) (i : ℕ) (μ : Fin 4) (δ : ℝ) (e : ℕ → Mark → ℂ) : Prop :=
  ∀ p, upperHalf D i μ δ [p] →
    ConjugatePair (fun N => e N p) (fun N => e N (reflM D.θ μ p))

theorem GoodForm.expansion (h : GoodForm D i μ δ K) (b : BoundedForm D i μ δ K)
    {e : ℕ → Mark → ℂ} (he : Reflects D i μ δ e) :
    GoodForm D i μ δ (expandedKernel K e) := by
  intro n w hw c
  simp only [block_identity]
  have g (j : Subrow w) : upperHalf D i μ δ (partWord w j) :=
    (hw j.1).sub (retained_sub _ j.2)
  have hrow (j : Subrow w) : ConjugatePair (fun N => partWeight w c (e N) j)
      (fun N => partWeight w (fun r => star (c r)) (e N ∘ reflM D.θ μ) j) :=
    (ConjugatePair.const (c j.1)).mul (deletion_rows e (reflM D.θ μ) (w j.1)
      (fun p hp => he p ((hw j.1).sub (List.singleton_sublist.2 hp))) j.2)
  exact moving_form (A := fun N j k => matrixWord D μ K N (partWord w j) (partWord w k))
    (x := fun N j => partWeight w c (e N) j)
    (y := fun N j => partWeight w (fun r => star (c r)) (e N ∘ reflM D.θ μ) j)
    (fun j k => b _ _ (g j) (g k)) (h.indexed _ g)
    (fun k => (hrow k).b) (fun j => (hrow j).drift)

#print axioms MassLift.expandedKernel
#print axioms MassLift.block_identity
#print axioms MassLift.Reflects
#print axioms MassLift.GoodForm.expansion

end MassLift
end
