import ChargeLimit.Bank
import ChargeLimit.CommonFit

/-! The test on the ordered data involves countably many numbers,
grouped into five-by-five Gram matrices and one shared cost. Exact
identities are conclusions even when the input only gives separate
rational fits to the finite batches. -/
noncomputable section
open Paper Filter MeasureTheory
namespace ChargeLimit.Ordered
open Physical Moment Monomials
variable (B : TestFamily)

abbrev Measurements := (B.MomentEquation → Fin 5 → ℂ) × (Fin 5 → ℂ)
def measurements (D : Data) : Measurements B := (gram B D,clockSample D)

def row (a : Measurements B) (q : B.MomentEquation) (x : Fit) : ℂ :=
  combine (kind q.1.val.2.2) (a.1 q) (x 0) (x 1) (x 2) 1

def energy (a : Measurements B) (x : Fit) : ℝ :=
  (combine .mixed a.2 (x 0) (x 1) (x 2) 0).re

def zero (a : Measurements B) (x : Fit) : Prop :=
  energy B a x = 0 ∧ ∀ q, row B a q x = 0

def readings (a : Measurements B) (s : B.MomentBatch) (x : Fit) :
    (↥s.val → ℂ) × ℝ := (fun q => row B a q.val x,energy B a x)

def Passes (a : Measurements B) : Prop :=
  ∀ s : B.MomentBatch, ∀ ε : ℝ, 0 < ε → ∃ x : RationalFit,
    ‖readings B a s (rationalFit x)‖ < ε

variable {D : Data} {M : Functional}
lemma readings_eq (h : Reads D 6 M) (s : B.MomentBatch) (x : Fit) :
    readings B (measurements B D) s x = B.meanData M s.val x :=
  Prod.ext (funext fun q => error_eq B h q.val x) (vacuumCost_eq h x)

lemma passes_iff (h : Reads D 6 M) :
    Passes B (measurements B D) ↔ ∀ s : B.MomentBatch, B.MeanFit M s.val := by
  simp only [Passes,readings_eq B h,TestFamily.MeanFit]

lemma zero_iff (h : Reads D 6 M) (x : Fit) :
    zero B (measurements B D) x ↔
      Moment.cost M x = 0 ∧ ∀ q, B.momentError M q (x 0) (x 1) (x 2) 1 = 0 := by
  change (vacuumCost D x = 0 ∧ ∀ q, error B D q x = 0) ↔ _
  simp only [vacuumCost_eq h,error_eq B h]

variable {S : Type} [MeasurableSpace S] {P : Measure S} {T : S → QuantumTheory}
    (hw : ∀ᵐ s ∂P, IsWightman (T s) ∧ Interacting (T s))
    (ha : ∀ {k}, k ≤ 6 → Averages P T D k) (hc : Controlled P T 6)
include hw ha hc

theorem common_iff : Passes B (measurements B D) ↔ CommonWard P T := by
  have hW := hw.mono fun _ => And.left
  obtain ⟨N,hN⟩ := (controlled_raw hW ha hc).represents
  rw [passes_iff B ((reads_iff hW ha hc).mpr hN),B.common_fit_iff hN hw]

theorem exact_iff (x : Fit) :
    zero B (measurements B D) x ↔
      ∀ᵐ s ∂P, ∃ W : IsWightman (T s), Interacting (T s) ∧ WardData (kin W) (x 0) (x 1) (x 2) := by
  have hW := hw.mono fun _ => And.left
  obtain ⟨N,hN⟩ := (controlled_raw hW ha hc).represents
  rw [zero_iff B ((reads_iff hW ha hc).mpr hN),B.exact_mean_iff hN hw]

end ChargeLimit.Ordered
