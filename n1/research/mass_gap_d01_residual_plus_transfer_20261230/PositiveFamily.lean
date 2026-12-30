import MassLift.ReflectedRows

/-! Reflection positivity on a finite list of all the ordered subwords. -/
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

theorem upperHalf.sub {w v : Word} (hw : upperHalf D i μ δ w) (h : v.Sublist w) :
    upperHalf D i μ δ v :=
  ⟨fun p hp => hw.1 p (h.subset hp),fun p hp => hw.2.1 p (h.subset hp),
    fun p hp => hw.2.2.1 p (h.subset hp),hw.2.2.2.sublist h⟩

def matrixWord (D : Notes tr) (μ : Fin 4) (K : ℕ → Word → ℂ) (N : ℕ)
    (w v : Word) := K N (reflW D.θ μ w ++ v)

def GoodForm (D : Notes tr) (i : ℕ) (μ : Fin 4) (δ : ℝ) (K : ℕ → Word → ℂ) : Prop :=
  ∀ (n : ℕ) (w : Fin n → Word), (∀ j, upperHalf D i μ δ (w j)) → ∀ c : Fin n → ℂ,
    real_positive (fun N => ∑ j, ∑ k, star (c j) * c k * matrixWord D μ K N (w j) (w k))

theorem GoodForm.indexed (h : GoodForm D i μ δ K) {ι : Type} [Fintype ι]
    (w : ι → Word) (hw : ∀ j, upperHalf D i μ δ (w j)) (c : ι → ℂ) :
    real_positive (fun N => ∑ j, ∑ k, star (c j) * c k * matrixWord D μ K N (w j) (w k)) := by
  let e := (Fintype.equivFin ι).symm
  have p := h _ (fun j => w (e j)) (fun j => hw (e j)) (fun j => c (e j))
  have ex (N : ℕ) :
      (∑ j, ∑ k, star (c (e j)) * c (e k) * matrixWord D μ K N (w (e j)) (w (e k))) =
      ∑ j, ∑ k, star (c j) * c k * matrixWord D μ K N (w j) (w k) := by
    exact (e.sum_comp (fun j => ∑ k, star (c j) * c (e k) *
      matrixWord D μ K N (w j) (w (e k)))).trans
      (Finset.sum_congr rfl fun j _ => e.sum_comp (fun k =>
        star (c j) * c k * matrixWord D μ K N (w j) (w k)))
  simpa only [ex] using p

def BoundedForm (D : Notes tr) (i : ℕ) (μ : Fin 4) (δ : ℝ) (K : ℕ → Word → ℂ) : Prop :=
  ∀ w v, upperHalf D i μ δ w → upperHalf D i μ δ v →
    LateBound (fun N => matrixWord D μ K N w v)

abbrev Subrow {n : ℕ} (w : Fin n → Word) := Σ j, Mask (w j)

def partWord {n : ℕ} (w : Fin n → Word) (j : Subrow w) : Word :=
  retained (w j.1) j.2

def partWeight {n : ℕ} (w : Fin n → Word) (c : Fin n → ℂ) (e : Mark → ℂ)
    (j : Subrow w) : ℂ :=
  c j.1 * deletion e (w j.1) j.2

#print axioms MassLift.upperHalf.sub
#print axioms MassLift.matrixWord
#print axioms MassLift.GoodForm
#print axioms MassLift.GoodForm.indexed
#print axioms MassLift.BoundedForm
#print axioms MassLift.Subrow
#print axioms MassLift.partWord
#print axioms MassLift.partWeight

end MassLift
end
