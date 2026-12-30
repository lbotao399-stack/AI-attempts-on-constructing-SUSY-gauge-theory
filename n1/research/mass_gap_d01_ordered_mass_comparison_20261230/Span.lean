import OrderedMass.Threshold

/-! Uniform estimates extend from a finite set of generators to its complex span. -/
noncomputable section
namespace OrderedMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open LatticeGap Filter Topology
variable {tr : Trajectory} {i j n : ℕ} {ε σ : ℝ} {γ : List (Fin 4)} {l : List Factor}
variable {F : Correction} {V W : Label}

def uniform (tr : Trajectory) (F : Correction) (n : ℕ) (V : Label)
    (γ : List (Fin 4)) (l : List Factor) (ε : ℝ) : Prop :=
  ∃ c : ℝ, ∀ i N, size F i N V γ l ≤ c * cost tr n γ l ε N

theorem size_zero (F : Correction) (i N : ℕ) (γ : List (Fin 4)) (l : List Factor) :
    size F i N 0 γ l = 0 := by simp [size, coeff]

theorem size_add (F : Correction) (i N : ℕ) (V W : Label)
    (γ : List (Fin 4)) (l : List Factor) :
    size F i N (V+W) γ l ≤ size F i N V γ l + size F i N W γ l := by
  simp only [size, coeff, map_add, Finsupp.add_apply]
  exact norm_add_le _ _

theorem size_scalar (F : Correction) (i N : ℕ) (c : ℂ) (V : Label)
    (γ : List (Fin 4)) (l : List Factor) :
    size F i N (c • V) γ l = ‖c‖ * size F i N V γ l := by
  simp only [size, coeff, map_smul, Finsupp.smul_apply]
  exact norm_smul c _

theorem uniform_span (h : ∀ V ∈ basisSet n, uniform tr F n V γ l ε)
    (hV : V ∈ Label.dim n) : uniform tr F n V γ l ε := by
  rw [← basis_span] at hV
  induction hV using Submodule.span_induction with
  | mem V hv => exact h V hv
  | zero => exact ⟨0, fun i N => by simp [size_zero]⟩
  | add V W _ _ hi hj =>
    obtain ⟨a,ha⟩ := hi
    obtain ⟨b,hb⟩ := hj
    refine ⟨a+b, fun i N => ?_⟩
    rw [add_mul]
    exact (size_add _ _ _ _ _ _ _).trans (add_le_add (ha i N) (hb i N))
  | smul c V _ hi =>
    obtain ⟨a,ha⟩ := hi
    refine ⟨‖c‖*a, fun i N => ?_⟩
    rw [size_scalar, mul_assoc]
    exact mul_le_mul_of_nonneg_left (ha i N) (norm_nonneg c)

#print axioms OrderedMass.uniform
#print axioms OrderedMass.size_zero
#print axioms OrderedMass.size_add
#print axioms OrderedMass.size_scalar
#print axioms OrderedMass.uniform_span

end OrderedMass
end
