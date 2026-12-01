import YM.QCD.Grass.Schur
import Mathlib.Tactic

/- A positive comparison vector bounds the kinetic energy on an arbitrary
finite site set. This uses the original Wilson scalar hopping coefficient. -/
noncomputable section
open Finset
namespace WilsonMajorana

variable {V : Type*} [Fintype V]

theorem weighted_hopping_bound (K : V → V → ℝ) (w u : V → ℝ) (s : ℝ)
    (nonneg : ∀ i j, 0 ≤ K i j) (symm : ∀ i j, K i j = K j i)
    (positive : ∀ i, 0 < w i) (row_bound : ∀ i, ∑ j, K i j * w j ≤ s * w i) :
    ∑ i, ∑ j, K i j * u i * u j ≤ s * ∑ i, (u i)^2 := by
  classical
  let g (i : V) := u i / w i
  have hu (i : V) : u i = w i * g i := by
    dsimp [g]
    field_simp [(positive i).ne']
  let term (i j : V) := K i j * w i * w j * (g i)^2
  have point (i j : V) :
      2 * (K i j * u i * u j) ≤ term i j + term j i := by
    dsimp [term]
    rw [← symm i j, hu i, hu j]
    have h := mul_nonneg (mul_nonneg (mul_nonneg (nonneg i j) (positive i).le)
      (positive j).le) (sq_nonneg (g i - g j))
    linarith only [h]
  have row (i : V) : (∑ j, term i j) ≤ s * (u i)^2 := by
    calc
      _ = w i * (g i)^2 * ∑ j, K i j * w j := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        dsimp [term]
        ring
      _ ≤ w i * (g i)^2 * (s * w i) :=
        mul_le_mul_of_nonneg_left (row_bound i) (mul_nonneg (positive i).le (sq_nonneg _))
      _ = s * (u i)^2 := by rw [hu i]; ring
  have h := sum_le_sum (s := (univ : Finset V)) fun i _ =>
    sum_le_sum (s := (univ : Finset V)) fun j _ => point i j
  simp_rw [← mul_sum, sum_add_distrib] at h
  have flip : (∑ i, ∑ j, term j i) = ∑ i, ∑ j, term i j := sum_comm
  rw [flip] at h
  have ht := sum_le_sum (s := (univ : Finset V)) fun i _ => row i
  rw [← mul_sum] at ht
  linarith only [h, ht]

/-- Shells 0 through 3 encode one through four nonzero residue coordinates.
Each row counts neighbors after removal of the all-zero residue. -/
def shellCounts : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1,6,0,0; 2,2,4,0; 0,3,3,2; 0,0,4,4]

def shellWeight : Fin 4 → ℝ := ![269,310,324,331]

private lemma shellWeight_pos (i : Fin 4) : 0 < shellWeight i := by
  fin_cases i <;> norm_num [shellWeight]

theorem three_cell_rows (i : Fin 4) :
    (∑ j, shellCounts i j * shellWeight j) ≤
    (8 - 2 * (1/24 + 1/3720)) * shellWeight i := by
  fin_cases i <;> norm_num [shellCounts, shellWeight, Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three]

/-- The multiplicity hypothesis records exactly the four residue-shell counts.
The number of sites in V is unrestricted. K is the unnormalized adjacency. -/
theorem three_cell_kinetic_bound (K : V → V → ℝ) (shell : V → Fin 4)
    (nonneg : ∀ i j, 0 ≤ K i j) (symm : ∀ i j, K i j = K j i)
    (counts : ∀ i l, (∑ j, if shell j = l then K i j else 0) = shellCounts (shell i) l)
    (u : V → ℝ) :
    (1/24 + 1/3720) * (∑ i, (u i)^2) ≤
    4 * (∑ i, (u i)^2) - (1/2) * ∑ i, ∑ j, K i j * u i * u j := by
  classical
  have row (i : V) : (∑ j, K i j * shellWeight (shell j)) =
      ∑ l, shellCounts (shell i) l * shellWeight l := by
    simp_rw [← counts, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    simp [ite_mul]
  have h := weighted_hopping_bound K (fun i => shellWeight (shell i)) u
    (8 - 2 * (1/24 + 1/3720)) nonneg symm (fun i => shellWeight_pos (shell i))
    (fun i => (row i).trans_le (three_cell_rows (shell i)))
  linarith only [h]

/-- Cell edges are computed in residue coordinates, before any gauge field is
chosen. Residue 0 gives a zero Dirichlet boundary weight. -/
def residueWeight (r : Fin 4 → Fin 3) : ℕ :=
  match (Finset.univ.filter (fun j => r j ≠ 0)).card with
  | 0 => 0
  | 1 => 269
  | 2 => 310
  | 3 => 324
  | _ => 331

def neighborResidue (r : Fin 4 → Fin 3) (axis : Fin 4) (step : Fin 3) : Fin 4 → Fin 3 :=
  fun j => if j = axis then r j + step else r j

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem residue_certificate : ∀ r : Fin 4 → Fin 3, r ≠ 0 →
    155 * (∑ j, (residueWeight (neighborResidue r j 1)
      + residueWeight (neighborResidue r j 2))) ≤ 1227 * residueWeight r := by
  decide

end WilsonMajorana
#print axioms WilsonMajorana.weighted_hopping_bound
#print axioms WilsonMajorana.three_cell_rows

#print axioms WilsonMajorana.three_cell_kinetic_bound

#print axioms WilsonMajorana.residue_certificate
