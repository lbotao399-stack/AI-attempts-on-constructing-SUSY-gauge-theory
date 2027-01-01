import WeightTurn.Reversal
import LatticeGap.Checks.Bilinear

/-! At an arbitrary cutoff, the nonzero subblocks have doubled weight at least six, and the derivatives of the profile contribute twice their length. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter Recon.Quarter
namespace WeightTurn

def entry {tr : Trajectory} (R : Renormalization tr) (i N : ℕ) (V : Label)
    (γ : List (Fin 4)) (m : ℕ) : Raw := piece m (R.ren i N V γ)

variable {tr : Trajectory} {R : Renormalization tr} {i N d m : ℕ} {V : Label}
    {γ : List (Fin 4)}

theorem in_band (h : V ∈ Label.dim d) (e : entry R i N V γ m ≠ 0) :
    6 ≤ m ∧ m + 2 * γ.length ≤ d := by
  have v := R.ren_dim i N d V h γ
  have a : 6 ≤ m := by
    by_contra! g
    have u := LatticeGap.polyDim_mono (show m ≤ 5 by omega) (gauge_dim v m)
    rw [polyDim_five] at u
    exact e u
  have b : m ≤ d - 2 * γ.length := le_of_not_gt fun t => e (above v.1 t)
  exact ⟨a,by omega⟩

theorem reversed (r : Reflects R i N) (h : PureWeight d V) (γ : List (Fin 4)) (m : ℕ) :
    Complex.I^d • entry R i N (lQuarter V) γ m =
    Complex.I^(m+2*γ.length) • rawQuarter (entry R i N V γ m) := by
  have p := congrArg (piece m) (r.inverse V γ)
  have u (P : Raw) : piece m (inversion P) = inversion (piece m P) := by
    simp only [inversion,AlgHom.comp_apply,spatial]
  rw [h.character,map_smul,Finsupp.smul_apply,map_smul,map_smul,u,grade,smul_smul] at p
  rw [pow_add,pow_mul,Complex.I_sq,mul_comm]
  exact p

theorem parity_entry (r : Reflects R i N) (h : PureWeight d V) (γ : List (Fin 4)) (m : ℕ) :
    (-1:ℂ)^d • entry R i N V γ m = (-1:ℂ)^m • entry R i N V γ m := by
  have p := congrArg (piece m) (r.parity V γ)
  have u (P : Raw) : piece m (par P) = par (piece m P) := by
    rw [←raw_square,axial,axial,raw_square]
  rw [h.parity,map_smul,Finsupp.smul_apply,map_smul,u,raw_grade_parity] at p
  exact p

end WeightTurn

#print axioms WeightTurn.in_band
#print axioms WeightTurn.reversed
#print axioms WeightTurn.parity_entry
