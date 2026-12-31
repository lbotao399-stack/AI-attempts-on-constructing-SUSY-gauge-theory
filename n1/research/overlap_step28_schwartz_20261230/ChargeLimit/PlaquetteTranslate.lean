import ChargeLimit.PlaquetteContract
import ChargeLimit.PlaquetteBounds
import ChargeLimit.ContactTranslate

/-! The same six-by-six block occurs at every site. This conclusion
uses the four antiperiodic seams of the target. -/
noncomputable section
open Paper Matrix MeasureTheory Filter
open scoped Topology
namespace ChargeLimit.Plaquette
open Haar Contact ChargeLimit.Finite
variable {N : ℕ+} {c : SU2 → ℝ}

def label (p : Face) (α : Fin 4) : Paper.Field := .strength p.val.1 p.val.2 α

def labels (p q : Face) (α γ : Fin 4) : Fin 2 → Paper.Field := ![label p α,label q γ]

lemma letters_pair (p q : Face) (α γ : Fin 4) (x : Fin 2 → Lattice N) :
    letters 1 (labels p q α γ) x = pair (x 0,p) (x 1,q) α γ := by
  funext U
  simp [letters,List.ofFn_succ,identity_mixed,labels,pair,letter,label]

theorem upper_entry (hc : IsCutoff c) (hw : IndexWindow N c) (β : ℝ)
    (p q : Face) (x : Fin 2 → Lattice N) :
    expectation β c (letters 1 (labels p q 0 1) x) = (gram N β c (x 0,p) (x 1,q) : ℂ) := by
  rw [letters_pair,expectation_pair hc hw β (show Same 0 1 by unfold Same; decide)]
  simp [chargeConj]

theorem lower_entry (hc : IsCutoff c) (hw : IndexWindow N c) (β : ℝ)
    (p q : Face) (x : Fin 2 → Lattice N) :
    expectation β c (letters 1 (labels p q 2 3) x) = -(gram N β c (x 0,p) (x 1,q) : ℂ) := by
  rw [letters_pair,expectation_pair hc hw β (show Same 2 3 by unfold Same; decide)]
  simp [chargeConj]

def block (N : ℕ+) (β : ℝ) (c : SU2 → ℝ) : Matrix Face Face ℝ :=
  (gram N β c).submatrix (Prod.mk 0) (Prod.mk 0)

theorem constant (hc : IsCutoff c) (hw : IndexWindow N c) (β : ℝ)
    (p q : Face) (x : Lattice N) :
    gram N β c (x,p) (x,q) = block N β c p q := by
  apply transverse_constant (fun y => gram N β c (y,p) (y,q)) _ x
  intro y μ
  have h := Step17Prep.Finite.expectation_renWord_translate β c μ 1 Contact.id_graded
    (labels p q 0 1) (fun _ => y)
  have hz : Step17Prep.Finite.wordSign (Step17Prep.Finite.targetCut N) μ
      (labels p q 0 1) (fun _ => y) = 1 := by
    simp [Step17Prep.Finite.wordSign,Fin.prod_univ_two,labels,label,Step17Prep.Finite.fieldSign]
  rw [hz,one_mul] at h
  change expectation β c (letters 1 (labels p q 0 1) (fun _ => y + unitStep μ)) =
    expectation β c (letters 1 (labels p q 0 1) (fun _ => y)) at h
  rw [upper_entry hc hw,upper_entry hc hw] at h
  exact Complex.ofReal_injective h

theorem block_positive (N : ℕ+) (β : ℝ) (hc : IsCutoff c) : (block N β c).PosDef :=
  (positive N β hc).submatrix (fun _ _ h => (Prod.mk.inj h).2)

end ChargeLimit.Plaquette
