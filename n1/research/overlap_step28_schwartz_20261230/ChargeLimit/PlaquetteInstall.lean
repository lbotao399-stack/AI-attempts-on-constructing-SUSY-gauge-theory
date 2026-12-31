import ChargeLimit.PlaquetteCongruence

/-! Write real output labels and both orientations into the exact
matrix argument of Paper.latticeCorrelation. All other rows stay fixed. -/
noncomputable section
open Paper Matrix MeasureTheory Filter
open scoped Topology
namespace ChargeLimit.Plaquette
open Haar Contact ChargeLimit.Finite
variable {N : ℕ+} {c : SU2 → ℝ}


variable {ι : Type} {out : ι → Paper.Field}

def line (s : Bool) (v : Mode → ℂ) : Paper.Field → ℂ :=
  Function.extend (slot s) (fun t => if t.2 then v t.1 else 0) (fun _ => 0)

lemma line_support (s : Bool) (v : Mode → ℂ) (m : Paper.Field) (hm : line s v m ≠ 0) :
    ∃ i j a, m = .strength i j (spin s a) := by
  by_cases h : m ∈ Set.range (slot s)
  · obtain ⟨⟨t,b⟩,rfl⟩ := h
    cases b <;> exact ⟨_,_,t.2,rfl⟩
  exact (hm (Function.extend_apply' _ _ _ h)).elim

def install (out : ι → Paper.Field) (s : Bool) (T : Matrix ι Mode ℂ) (Z : MatrixZ) :
    MatrixZ := Matrix.of (Function.extend out (fun i => line s (T i)) (fun l => Z l))

lemma install_apply (ho : Function.Injective out) (s : Bool) (T : Matrix ι Mode ℂ)
    (Z : MatrixZ) (i : ι) : install out s T Z (out i) = line s (T i) :=
  ho.extend_apply (fun j => line s (T j)) (fun k => Z k) i

theorem install_else (s : Bool) (T : Matrix ι Mode ℂ) (Z : MatrixZ)
    {l : Paper.Field} (h : l ∉ Set.range out) : install out s T Z l = Z l :=
  Function.extend_apply' (fun j => line s (T j)) (fun k => Z k) l h

theorem install_chiral (ho : Function.Injective out) (s : Bool) (T : Matrix ι Mode ℂ)
    (Z : MatrixZ) (i : ι) : Chiral (install out s T Z) (out i) s := by
  intro m
  rw [install_apply ho]
  exact line_support s _ m

theorem install_graded (ho : Function.Injective out) (hf : ∀ i, (out i).fermionic)
    (s : Bool) (T : Matrix ι Mode ℂ) {Z : MatrixZ} (hz : Graded Z) :
    Graded (install out s T Z) := by
  intro l m hn
  by_cases h : l ∈ Set.range out
  · obtain ⟨i,rfl⟩ := h
    by_contra he
    obtain ⟨a,b,j,rfl⟩ := install_chiral ho s T Z i m he
    exact hn (iff_of_true (hf i) trivial)
  rw [install_else s T Z h]
  exact hz l m hn

theorem install_rows (ho : Function.Injective out) (s : Bool) (T : Matrix ι Mode ℂ)
    (Z : MatrixZ) : rows (install out s T Z) s out = T := by
  ext i m : 1
  rw [rows,Matrix.of_apply,coeffs,install_apply ho,line,
    (slot_injective s).extend_apply,(slot_injective s).extend_apply]
  exact sub_zero _

end ChargeLimit.Plaquette
