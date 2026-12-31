import DerivativeFields.Gluing
import DerivativeFields.Separated
import LatticeDag.Split.Descend
import LatticeDag.Ordered.Root

/-! # Replacing the derivative operations -/

noncomputable section
namespace DerivativeFields
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

open Filter Topology Function MeasureTheory GoT LatticeGap
open LatticeDag LatticeDag.FieldNodes LatticeDag.Ordered LatticeDag.OneMap
variable {tr : Trajectory} {R : Renormalization tr} {k n : ℕ} {μ : Fin 4}
variable {G : Points} {o : Ops} {V : Label}
open scoped ContDiff
open LatticeGap.Xi LatticeDag.Xi
variable {f : Fin k → Test} {x : Fin k → E4} {j : Fin k}
variable {P : Programme} {E : Euclid P} {R' : Renormalization P.tr}
variable {s : Selection P.R} {D : Module.End ℂ Label}
open XuGap.ActualFiniteSU2OverlapU01
variable {F : Fam} {i N : ℕ} {γ : List (Fin 4)}
variable {A : Submodule ℂ Fam} {B : ℕ → Submodule ℂ Fam}
open LatticeDag.Symmetry
variable {a b : Fin 4}
open OneChoice
variable {J : ℕ → Renormalization tr} {q : ℕ → Module.End ℂ Label}
variable {M : ℕ → Label →ₗ[ℂ] Fam}
open LatticeDag.Construct
variable {O : Selection P.R → Moves} {H : Selection P.R → Points} {Y : Ordered.Fields P}

/-! A single choice of the derivative operations that leaves rotations untouched. -/

/-- Replace only the linear derivatives at cost two in the filtration. -/
def install (O : Selection P.R → Moves)
    (L : Selection P.R → Fin 4 → Module.End ℂ Label) (hd : ∀ s μ, Raises (L s μ)) :
    Selection P.R → Moves := fun s => { O s with der := L s, der_dim := hd s }

theorem install_rot (L : Selection P.R → Fin 4 → Module.End ℂ Label)
    (hd : ∀ s μ, Raises (L s μ)) (s : Selection P.R) :
    (install O L hd s).ops.rot = (O s).ops.rot := rfl

/-- The prescription is fixed at the level of the selected lattice sequences. -/
def Rule (P : Programme) (O : Selection P.R → Moves) (R' : Renormalization P.tr) : Prop :=
  ∀ s μ, Insertion R' s μ ((O s).der μ)

theorem rule_iff (sm : LatticeDag.Split.SmoothPoints E)
    (hw : SeparatedWordsO P R' E) (ho : ∀ s, E.o s = (O s).ops) :
    Rule P O R' ↔ FieldNodes.Derivatives P E := by
  apply forall_congr' fun s => ?_
  rw [clause_iff, ho]
  exact forall_congr' fun μ => insertion_iff (sm s) hw

def Fits (P : Programme) (R' : Renormalization P.tr) : Prop :=
  ∀ s : Selection P.R, ∀ μ, Calibration R' s μ

theorem install_iff (O : Selection P.R → Moves)
    (sm : LatticeDag.Split.SmoothPoints E) (hw : SeparatedWordsO P R' E) :
    Fits P R' ↔ ∃ L hd, Rule P (install O L hd) R' := by
  constructor
  · intro hf
    have h (s : Selection P.R) (μ : Fin 4) := (operator_iff (sm s) hw).mp (hf s μ)
    choose L hd he using h
    exact ⟨L, hd, he⟩
  rintro ⟨L, hd, he⟩ s μ
  exact calibrate (hd s μ) (he s μ)

section
open LatticeDag.BoundsSplit
variable {notes : Notes P.tr} {aux : LatticeGap.Xi.Auxiliary P}
variable {K : ℕ → Renormalization P.tr}

/-! One set of derivatives for every selection and admissible change of ordering. -/

/-- One tuple works for every ordered prescription satisfying the estimates,
including every selection, before asking for any point functions. -/
theorem uniform_rule (l : Levels K A) (co : Coherent K A P.R) :
    ∃ (L : Fin 4 → Module.End ℂ Label) (hd : ∀ μ, Raises (L μ)),
      (∀ μ, Tied P.R A μ (L μ)) ∧ (∀ μ, Axial μ (L μ)) ∧
      ∀ (Y : Ordered.Fields P) (O : Selection P.R → Moves),
        Ordered.Near P.tr (corrA P.R) (corrAO Y.R) →
          Rule P (install O (fun _ => L) (fun _ => hd)) Y.R := by
  obtain ⟨L, hd, ht, ha⟩ := l.operators co
  exact ⟨L, hd, ht, ha, fun _ _ hn s μ => tied_insertion co.covers.admitted (ht μ) hn s⟩

end

#print axioms DerivativeFields.install
#print axioms DerivativeFields.install_rot
#print axioms DerivativeFields.Rule
#print axioms DerivativeFields.rule_iff
#print axioms DerivativeFields.Fits
#print axioms DerivativeFields.install_iff
#print axioms DerivativeFields.uniform_rule

end DerivativeFields
end
