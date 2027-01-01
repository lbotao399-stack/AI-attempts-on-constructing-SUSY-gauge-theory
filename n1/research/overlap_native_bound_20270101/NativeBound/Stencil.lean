import NativeBound.Letters
import NativeBound.Control
import NativeBound.Terminal

/-! Model a finite list of bare monomials per basis input, before putting in the physical mesh. Coefficients may vary with the period and cutoff. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open NativeFlow
namespace NativeBound

open LatticeGap (Factor wordWeight)
open LatticeDag.Symmetry (coeffL)
variable {tr : Trajectory} {s N r q t d i : ℕ} {w : Width}
variable {x : ℝ} {h : ℕ → ℝ} {E : ℕ → ℕ → Prop} {n : ℕ}
variable {T : ∀ i N, E i N → Raw}
open WeightTurn

structure Expansion (tr : Trajectory) (x : ℝ) (h : ℕ → ℝ) (n : ℕ)
    {E : ℕ → ℕ → Prop} (T : ∀ i N, E i N → Raw) where
  count : ℕ
  atom : Fin count → Raw
  boson : Fin count → ℕ
  fermion : Fin count → ℕ
  filtered : ∀ j, atom j ∈ LatticeGap.polyDim n
  homogeneous : ∀ j, piece n (atom j) = atom j
  mixing : Fin count → ∀ i N, E i N → ℂ
  bounded : ∀ j, ∃ c : ℝ, 0 ≤ c ∧ ∀ i N (u : E i N), ‖mixing j i N u‖ ≤ c
  exactSum : ∀ i N (u : E i N), T i N u = ∑ j, mixing j i N u •
    ((((h N)⁻¹ ^ fermion j * (gluon tr x N)⁻¹ ^ boson j : ℝ) : ℂ) • atom j)

theorem Expansion.degree (u : E i N) (L : Expansion tr x h n T) :
    T i N u ∈ LatticeGap.polyDim n := by
  rw [L.exactSum]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (L.filtered j))

theorem Expansion.pure (u : E i N) (L : Expansion tr x h n T) :
    piece n (T i N u) = T i N u := by
  rw [L.exactSum,map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul,map_smul,L.homogeneous]

theorem Expansion.term (L : Expansion tr x h n T)
    (m : Antitone tr.a) (p : 1 < x) (b : ∀ k, 1 ≤ h k) (l : List Factor) (j : Fin L.count) :
    Control tr (E := E) fun i N u =>
      ‖coeffL l (L.mixing j i N u •
        ((((h N)⁻¹ ^ L.fermion j * (gluon tr x N)⁻¹ ^ L.boson j : ℝ) : ℂ) • L.atom j))‖ := by
  obtain ⟨c,z,t⟩ := L.bounded j
  have a := stencil_cost m p h b (L.boson j) (L.fermion j)
  refine ⟨_,(constant tr z).mul (a.mul (constant tr (norm_nonneg (coeffL l (L.atom j))))),
    fun i N u => ?_⟩
  dsimp only
  rw [map_smul,map_smul,norm_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (a.nonneg _)]
  exact mul_le_mul_of_nonneg_right (t i N u) (mul_nonneg (a.nonneg _) (norm_nonneg _))

theorem Expansion.cost (L : Expansion tr x h n T)
    (m : Antitone tr.a) (p : 1 < x) (b : ∀ k, 1 ≤ h k) (l : List Factor) :
    Control tr (E := E) fun i N u => ‖coeffL l (T i N u)‖ := by
  refine (together _ (L.term m p b l)).down ?_
  intro i N u
  rw [L.exactSum,map_sum]
  exact norm_sum_le _ _

end NativeBound

#print axioms NativeBound.Expansion.degree
#print axioms NativeBound.Expansion.pure
#print axioms NativeBound.Expansion.term
#print axioms NativeBound.Expansion.cost
