import ChargeLimit.PositiveAverage
import ChargeLimit.FiveNodes

/-! Replace arbitrary left words by the adjoints of five explicit
evaluations of the same insertion. The chosen adjoint expansion is
irrelevant, by the Gram formula below. -/
noncomputable section
open MeasureTheory Filter Paper
open scoped InnerProductSpace
namespace ChargeLimit.Physical.Moment
open Monomials
variable {A B : Family} {m n : ℕ} {p : Bool}

def mate (ha : A ∈ words m) : Family := (adjoint ha).choose
lemma mate_mem (ha : A ∈ words m) : mate ha ∈ words m := (adjoint ha).choose_spec.1
lemma mate_adj (ha : A ∈ words m) {R : QuantumTheory} (V : Kinematics R) :
    Adj (A R) (mate ha R) := (adjoint ha).choose_spec.2 V

lemma gram_formula (ha : A ∈ words m) (B : Family) {R : QuantumTheory} (V : Kinematics R) :
    value R (mate ha * B) = ⟪(A R (vacuum V):R.H),(B R (vacuum V):R.H)⟫_ℂ := by
  rw [value_eq V,Pi.mul_apply,Module.End.mul_apply]
  exact ((mate_adj ha V).symm (vacuum V) (B R (vacuum V))).symm

variable {S : Type} [MeasurableSpace S] {P : Measure S} {T : S → QuantumTheory}
  {M : Functional}

lemma Represents.flip (h : Represents P T n M) (hw : ∀ᵐ s ∂P, IsWightman (T s))
    (ha : A ∈ words m) (hb : B ∈ words m) (hm : m + m ≤ n) :
    M (mate ha * B) = star (M (mate hb * A)) := by
  rw [h.average (words_mono hm (mul (mate_mem ha) hb)),
      h.average (words_mono hm (mul (mate_mem hb) ha)),Complex.star_def,← integral_conj]
  apply integral_congr_ae
  filter_upwards [hw] with s W
  rw [gram_formula ha B (kin W),gram_formula hb A (kin W)]
  exact (inner_conj_symm ..).symm

abbrev PolynomialFamily := ℂ → ℂ → ℂ → ℂ → Family

lemma sample_mem {F : PolynomialFamily} (hf : ∀ z y w t, Form m p (F z y w t)) (i : Fin 5) :
    samples F i ∈ words m := by
  fin_cases i <;> apply (hf _ _ _ _).degree

theorem Represents.five {F : PolynomialFamily} (h : Represents P T n M)
    (hw : ∀ᵐ s ∂P, IsWightman (T s)) (hf : ∀ z y w t, Form m p (F z y w t))
    (hm : m + m ≤ n) (hr : ∀ L : Functional, Row fun z y w t => L (F z y w t))
    (z y w t : ℂ) (hz : ∀ i, M (mate (sample_mem hf i) * F z y w t) = 0) :
    ∀ᵐ s ∂P, F z y w t (T s) = 0 := by
  have ha := (hf z y w t).degree
  let L := M.comp (LinearMap.mulLeft ℂ (mate ha))
  apply h.squared_zero hw (hf z y w t) hm (mate_mem ha) (mate_adj ha)
  apply (hr L).shape.samples_zero _ z y w t
  intro i
  rw [samples_apply L F]
  change M (mate ha * samples F i) = 0
  rw [h.flip hw ha (sample_mem hf i) hm,hz,star_zero]

end ChargeLimit.Physical.Moment
