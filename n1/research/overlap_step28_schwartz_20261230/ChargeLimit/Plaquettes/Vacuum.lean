import ChargeLimit.Bulk.EndPoint
import ChargeLimit.ContactTranslate

/-! Invariance of the oriented density under physical two-link displacements, including all four antiperiodic seams. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Plaquettes

open Step17Prep.Finite
open Force (action energy chord faces loop)
open Bulk (count mean scale Estimates)
open Minor (fermionic)
variable {N : ℕ+} {i j k : Fin 4} {β r s t u d A B C : ℝ} {c : SU2 → ℝ}
  {U : GaugeField (N*2)} {x : Paper.Lattice N} {y : Paper.Lattice (N*2)} {L : Ordered.Regulators}

lemma shifted (β : ℝ) (hc : IsCutoff c) (i : Fin 4) (U : GaugeField (N*2)) :
    Contact.density β c (translateGauge (fineDisplacement (unitStep i)) U) =
      Contact.density β c U := by
  apply Complex.ofReal_injective
  apply mul_right_cancel₀ (mass_ne (N:=N))
  rw [← Contact.weighted_one β hc,← Contact.weighted_one β hc]
  have h (V : GaugeField N) :
      berezin (gaussian (Contact.C N * overlap (opposite N) (translateGauge (unitStep i) V))) =
        berezin (gaussian (Contact.C N * overlap (opposite N) V)) :=
    (signed_berezin (opposite N) i _).symm.trans
      (congrArg (berezin (N:=N)) (gaussian_signed (opposite N) i V))
  simp only [Contact.weighted,wilsonWeight_translate,fermionLinks_translate,mul_one,h]

lemma zero_disp (N : ℕ+) : fineDisplacement (0:Paper.Lattice N) = 0 := by
  simpa using (fineSite_translate (0:Paper.Lattice N) 0).symm

lemma add_disp (x a : Paper.Lattice N) :
    fineDisplacement (x+a) = fineDisplacement x + fineDisplacement a := by
  apply add_left_cancel (a:=fineSite (0 : Paper.Lattice N))
  rw [← add_assoc,← fineSite_translate,← fineSite_translate,← fineSite_translate,add_assoc]

lemma inj (N : ℕ+) : Function.Injective (fineDisplacement (N:=N)) := by
  intro x z h
  apply site_injective
  simpa only [zero_add] using (fineSite_translate 0 x).trans
    ((congrArg (fineSite 0 + ·) h).trans (fineSite_translate 0 z).symm)

end ChargeLimit.Plaquettes
