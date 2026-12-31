import ChargeLimit.PlaquetteCanonical
import ChargeLimit.PlaquetteInstall
import ChargeLimit.PlaquetteSynthesis

/-! Both chiralities can be specified in a single matrix, keeping
every other output row fixed. -/
noncomputable section
open Paper Matrix MeasureTheory Filter
open scoped Topology
namespace ChargeLimit.Plaquette
open Haar Contact ChargeLimit.Finite
variable {N : ℕ+} {c : SU2 → ℝ}

open Ordered
open scoped SchwartzMap

variable {ι : Type} {s : Bool} {L : Regulators} {out : ι → Paper.Field}

abbrev Controls := Bool → Matrix Mode Mode ℂ

def output (i : Bool × Mode) := canonical i.1 i.2

lemma output_inj : Function.Injective output := by
  rintro ⟨s,i⟩ ⟨t,j⟩ (h : canonical s i = canonical t j)
  have he : s = t := by
    have hs : spin s i.2 = spin t j.2 := (Paper.Field.strength.inj h).2.2
    have hu (b : Bool) (k : Fin 2) : (spin b k).val < 2 ↔ b = true := by
      cases b <;> fin_cases k <;> decide
    have hst : s = true ↔ t = true := by rw [← hu s i.2,hs,hu]
    exact Bool.eq_iff_iff.mpr hst
  subst t
  rw [canonical_injective s h]

def program (T : Controls) (Z : MatrixZ) : MatrixZ :=
  Matrix.of (Function.extend output (fun i => line i.1 (T i.1 i.2)) (fun l => Z l))

lemma program_apply (T : Controls) (Z : MatrixZ) (s : Bool) (i : Mode) :
    program T Z (canonical s i) = line s (T s i) :=
  output_inj.extend_apply (fun m => line m.1 (T m.1 m.2)) (fun l => Z l) (s,i)

theorem program_else (T : Controls) (Z : MatrixZ) {l : Paper.Field}
    (h : l ∉ Set.range output) : program T Z l = Z l :=
  Function.extend_apply' (fun m : Bool × Mode => line m.1 (T m.1 m.2)) (fun k => Z k) l h

theorem program_chiral (T : Controls) (Z : MatrixZ) (s : Bool) (i : Mode) :
    Chiral (program T Z) (canonical s i) s := by
  intro m
  rw [program_apply]
  exact line_support s _ m

theorem program_graded (T : Controls) {Z : MatrixZ} (hz : Graded Z) :
    Graded (program T Z) := by
  intro l m hn
  by_cases h : l ∈ Set.range output
  · obtain ⟨⟨s,i⟩,rfl⟩ := h
    by_contra he
    obtain ⟨a,b,j,rfl⟩ := program_chiral T Z s i m he
    exact hn (iff_of_true (canonical_odd s i) trivial)
  rw [program_else T Z h]
  exact hz l m hn

theorem program_rows (T : Controls) (Z : MatrixZ) (s : Bool) :
    rows (program T Z) s (canonical s) = T s := by
  ext i m : 1
  rw [rows,Matrix.of_apply,coeffs,program_apply,line,
    (slot_injective s).extend_apply,(slot_injective s).extend_apply]
  exact sub_zero _

theorem program_iff (N : ℕ+) {a : ℝ} (ha : a ≠ 0) (β : ℝ) (hc : IsCutoff c)
    (Z : MatrixZ) (A : Controls) :
    (∃ T : Controls, ∀ s, coefficient N a β c (program T Z) s (canonical s) = A s) ↔
    ∀ s, (A s)ᵀ = -A s := by
  constructor
  · rintro ⟨T,ht⟩ s
    rw [← ht,coefficient,Matrix.transpose_smul,transported_alt,smul_neg]
  intro h
  choose T ht using (fun s => synthesize_scaled N ha β hc s (h s) twelve.le)
  exact ⟨T,fun s => by rw [coefficient,program_rows,ht]⟩

end ChargeLimit.Plaquette
