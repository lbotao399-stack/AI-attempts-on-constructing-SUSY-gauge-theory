import FiniteTargetExpectation

/-! Actual Target correlation under a signed unit torus displacement. The
sampled test relation states exactly the required antiperiodic transition
law; ordinary Euclidean translation is only a corollary on no-wrap supports.
The renormalization matrix is the same and obeys the original Target parity
condition. Prescribed contacts of the canonical corrected hierarchy are a
separate source input, not identified with this bare finite correlation. -/
set_option autoImplicit false
noncomputable section
open Paper Matrix MeasureTheory
open scoped BigOperators
namespace Step17Prep.Finite
variable {N : ℕ+}

/-- Source label parity determines the actual sign of a crossed seam. -/
def fieldSign (cut : Paper.Lattice N) (μ : Fin 4) (x : Paper.Lattice N) : Paper.Field → ℂ
  | .bilinear _ => 1
  | .strength _ _ _ => seam cut x μ

@[simp] theorem fieldSign_sq (cut : Paper.Lattice N) (μ : Fin 4) (x : Paper.Lattice N) (l : Paper.Field) :
    fieldSign cut μ x l * fieldSign cut μ x l = 1 := by
  cases l <;> simp [fieldSign]

/-- This is exactly the parity constraint in Paper.SuperYangMills. -/
def PreservesParity (Z : Matrix Paper.Field Paper.Field ℂ) : Prop :=
  ∀ l m, ¬ (l.fermionic ↔ m.fermionic) → Z l m = 0

theorem fieldSign_of_compatible (cut : Paper.Lattice N) (μ : Fin 4) (x : Paper.Lattice N)
    (l m : Paper.Field) (h : l.fermionic ↔ m.fermionic) :
    fieldSign cut μ x l = fieldSign cut μ x m := by
  cases l <;> cases m <;> simp [Paper.Field.fermionic,fieldSign] at *

/-- The literal renormalized factor of Paper.latticeCorrelation. -/
def renField (Z : Matrix Paper.Field Paper.Field ℂ) (l : Paper.Field) (x : Paper.Lattice N)
    (U : GaugeField (N*2)) : Grassmann N := ∑ m, Z l m • latticeField x U m

theorem signedSubst_field (cut : Paper.Lattice N) (μ : Fin 4) (x : Paper.Lattice N)
    (U : GaugeField (N*2)) (l : Paper.Field) :
    signedSubst cut μ (latticeField x (translateGauge (fineDisplacement (unitStep μ)) U) l) =
      fieldSign cut μ x l • latticeField (x+unitStep μ) U l := by
  cases l with
  | bilinear upper => simpa [fieldSign] using signedSubst_bilinear cut μ x U upper
  | strength ρ σ α => exact signedSubst_strength cut μ x U ρ σ α

/-- Renormalization does not mix odd and even fields, so one sign factors
from the same Z row without discarding any field. -/
theorem signedSubst_renField (cut : Paper.Lattice N) (μ : Fin 4) (x : Paper.Lattice N)
    (U : GaugeField (N*2)) (Z : Matrix Paper.Field Paper.Field ℂ) (hZ : PreservesParity Z)
    (l : Paper.Field) :
    signedSubst cut μ (renField Z l x (translateGauge (fineDisplacement (unitStep μ)) U)) =
      fieldSign cut μ x l • renField Z l (x+unitStep μ) U := by
  unfold renField
  simp only [map_sum, map_smul, signedSubst_field, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  by_cases h : l.fermionic ↔ m.fermionic
  · rw [← fieldSign_of_compatible cut μ x l m h, smul_comm]
  · simp [hZ l m h]

/-- Ordered source word, exactly as in Paper.latticeCorrelation. -/
def renWord (Z : Matrix Paper.Field Paper.Field ℂ) {k : ℕ} (l : Fin k → Paper.Field)
    (x : Fin k → Paper.Lattice N) (U : GaugeField (N*2)) : Grassmann N :=
  (List.ofFn fun j => renField Z (l j) (x j) U).prod

def wordSign (cut : Paper.Lattice N) (μ : Fin 4) {k : ℕ} (l : Fin k → Paper.Field)
    (x : Fin k → Paper.Lattice N) : ℂ := ∏ j, fieldSign cut μ (x j) (l j)

@[simp] theorem wordSign_sq (cut : Paper.Lattice N) (μ : Fin 4) {k : ℕ}
    (l : Fin k → Paper.Field) (x : Fin k → Paper.Lattice N) : wordSign cut μ l x * wordSign cut μ l x = 1 := by
  unfold wordSign
  rw [← Finset.prod_mul_distrib]
  simp

/-- No word reordering is used. Scalar AP signs factor from the ordered finite
noncommutative product, including repeated points. -/
private theorem ofFn_prod_smul {k : ℕ} (s : Fin k → ℂ) (w : Fin k → Grassmann N) :
    (List.ofFn fun j => s j • w j).prod = (∏ j, s j) • (List.ofFn w).prod := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons, ← smul_mul_smul_comm, ← ih]

theorem signedSubst_renWord (cut : Paper.Lattice N) (μ : Fin 4) (Z : Matrix Paper.Field Paper.Field ℂ)
    (hZ : PreservesParity Z) {k : ℕ} (l : Fin k → Paper.Field) (x : Fin k → Paper.Lattice N)
    (U : GaugeField (N*2)) :
    signedSubst cut μ (renWord Z l x (translateGauge (fineDisplacement (unitStep μ)) U)) =
      wordSign cut μ l x • renWord Z l (fun j => x j+unitStep μ) U := by
  unfold renWord wordSign
  rw [map_list_prod, List.map_ofFn]
  simp only [Function.comp_def, signedSubst_renField cut μ _ U Z hZ]
  exact ofFn_prod_smul (fun j => fieldSign cut μ (x j) (l j)) (fun j => renField Z (l j) (x j+unitStep μ) U)

/-- Multiplying by a deterministic scalar acts on the actual normalized
signed integral, not on a different measure. -/
theorem expectation_smul (β : ℝ) (c : SU2 → ℝ) (s : ℂ)
    (O : GaugeField (N*2) → Grassmann N) :
    expectation β c (fun U => s • O U) = s * expectation β c O := by
  unfold expectation latticeIntegral
  simp only [Algebra.mul_smul_comm, map_smul, smul_eq_mul]
  have he (U : GaugeField (N*2)) : (wilsonWeight β c U : ℂ) *
      (s * berezin (gaussian (onSpin chargeConj * overlap (targetCut N) (fermionLinks U)) * O U)) =
      s * ((wilsonWeight β c U : ℂ) * berezin (gaussian (onSpin chargeConj * overlap (targetCut N) (fermionLinks U)) * O U)) := by ring
  change (∫ U, (wilsonWeight β c U : ℂ) * (s * berezin (gaussian (onSpin chargeConj * overlap (targetCut N) (fermionLinks U)) * O U)) ∂gaugeMeasure (N*2)) / _ = s * (_ / _)
  simp_rw [he, integral_const_mul]
  unfold targetCut
  ring

/-- Unit-shift covariance of the literal normalized renormalized ordered field
word, with the actual product of AP signs. Z and denominator are unchanged. -/
theorem expectation_renWord_translate (β : ℝ) (c : SU2 → ℝ) (μ : Fin 4)
    (Z : Matrix Paper.Field Paper.Field ℂ) (hZ : PreservesParity Z)
    {k : ℕ} (l : Fin k → Paper.Field) (x : Fin k → Paper.Lattice N) :
    expectation β c (renWord Z l (fun j => x j+unitStep μ)) =
      wordSign (targetCut N) μ l x * expectation β c (renWord Z l x) := by
  have h := expectation_translate β c μ (renWord Z l x)
  unfold translatedObservable at h
  simp_rw [signedSubst_renWord (targetCut N) μ Z hZ l x] at h
  rw [expectation_smul] at h
  rw [← h, ← mul_assoc, wordSign_sq, one_mul]

/-- Reindex the finite site sum by the same displacement on all labels. -/
def tupleTranslation {k : ℕ} (d : Paper.Lattice N) : (Fin k → Paper.Lattice N) ≃ (Fin k → Paper.Lattice N) where
  toFun x j := x j+d
  invFun x j := x j-d
  left_inv := by intro x; funext j; exact add_sub_cancel_right _ _
  right_inv := by intro x; funext j; exact sub_add_cancel _ _

/-- The same finite Target sum written on its lattice profile, to expose the
ordinary finite permutation step without expanding the Grassmann definition. -/
def latticeWordSum (a β : ℝ) (c : SU2 → ℝ)
    (Z : Matrix Paper.Field Paper.Field ℂ) {k : ℕ} (l : Fin k → Paper.Field)
    (f : (Fin k → Paper.Lattice N) → ℂ) : ℂ :=
  ∑ x, (a:ℂ)^(4*k) * f x * expectation β c (renWord Z l x)

private theorem cancelWordSign (A f q s : ℂ) (hs : s*s=1) :
    A * (s*f) * (s*q) = A * f * q := by
  calc
    _ = (s*s)*(A*f*q) := by ring
    _ = _ := by rw [hs, one_mul]

private theorem signedReindexedSum {ι : Type*} [Fintype ι] (e : ι ≃ ι)
    (A : ℂ) (s f g w : ι → ℂ) (hs : ∀ x, s x * s x = 1)
    (hg : ∀ x, g (e x) = s x * f x) (hw : ∀ x, w (e x) = s x * w x) :
    (∑ x, A * g x * w x) = ∑ x, A * f x * w x := by
  calc
    _ = ∑ x, A * g (e x) * w (e x) := (Equiv.sum_comp e (fun x => A * g x * w x)).symm
    _ = _ := Finset.sum_congr rfl fun x _ => by rw [hg,hw]; exact cancelWordSign A (f x) (w x) (s x) (hs x)

theorem latticeWordSum_unit_covariant (a β : ℝ) (c : SU2 → ℝ) (μ : Fin 4)
    (Z : Matrix Paper.Field Paper.Field ℂ) (hZ : PreservesParity Z)
    {k : ℕ} (l : Fin k → Paper.Field) (f g : (Fin k → Paper.Lattice N) → ℂ)
    (hread : ∀ x, g (tupleTranslation (unitStep μ) x) = wordSign (targetCut N) μ l x * f x) :
    latticeWordSum a β c Z l g = latticeWordSum a β c Z l f := by
  let e := tupleTranslation (k := k) (unitStep μ : Paper.Lattice N)
  let w := fun x : Fin k → Paper.Lattice N => expectation β c (renWord Z l x)
  have hw (x : Fin k → Paper.Lattice N) : w (e x) = wordSign (targetCut N) μ l x * w x :=
    expectation_renWord_translate β c μ Z hZ l x
  exact signedReindexedSum e ((a:ℂ)^(4*k)) (wordSign (targetCut N) μ l) f g w
    (wordSign_sq (targetCut N) μ l) hread hw

/-- Literal joint-test finite correlation covariance with exactly the signed
sample relation. It is an honest finite torus theorem; no ordinary Euclidean
translation across the seam is inferred. -/
theorem latticeCorrelation_unit_covariant (a β : ℝ) (c : SU2 → ℝ) (μ : Fin 4)
    (Z : Matrix Paper.Field Paper.Field ℂ) (hZ : PreservesParity Z)
    {k : ℕ} (l : Fin k → Paper.Field) (f g : (Fin k → Paper.Space) → ℂ)
    (hread : ∀ x : Fin k → Paper.Lattice N,
      g (fun j => position a (x j+unitStep μ)) = wordSign (targetCut N) μ l x * f (fun j => position a (x j))) :
    latticeCorrelation (N := N) a β c Z l g = latticeCorrelation (N := N) a β c Z l f := by
  exact latticeWordSum_unit_covariant a β c μ Z hZ l
    (fun x : Fin k → Paper.Lattice N => f (fun j => position a (x j)))
    (fun x : Fin k → Paper.Lattice N => g (fun j => position a (x j))) hread

#print axioms fieldSign_of_compatible
#print axioms signedSubst_renField
#print axioms wordSign_sq
#print axioms signedSubst_renWord
#print axioms expectation_smul
#print axioms expectation_renWord_translate
#print axioms latticeWordSum_unit_covariant
#print axioms latticeCorrelation_unit_covariant
end Step17Prep.Finite
