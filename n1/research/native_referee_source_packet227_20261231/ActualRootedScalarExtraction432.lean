import ActualScalarPanel432
import Mathlib.Tactic

/-! Literal original Local/Scalar extraction on marked output
records. A SHORT no-open scalar contributes its evaluation at
identity, and the missing-mask correction is retained in the
exceptional packing. Long or open records are not scalar-extracted.
No independent numerical scalar table is fitted. -/
namespace ChargeCalibration
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap
open scoped BigOperators
noncomputable section

def flatConfig (n : ℕ) : Config n := fun _ => 1

/-- Actual zero-open-letter coefficient in the literal native
observation algebra. -/
def augmentation (n : ℕ) : Obs n →ₐ[ℂ] ℂ :=
  FreeAlgebra.lift ℂ (fun _ => 0)

theorem augmentation_scalar {n : ℕ} (z : ℂ) :
    augmentation n (algebraMap ℂ (Obs n) z) = z := by
  simp [augmentation]

/-- Actual fermion parity on the native free observation algebra.
The augmentation ignores every generator, so an odd polynomial has
zero scalar coefficient before any normalization or inversion. -/
def obsParity (n : ℕ) : Obs n →ₐ[ℂ] Obs n :=
  FreeAlgebra.lift ℂ (fun x : Slot n => -FreeAlgebra.ι ℂ x)

theorem augmentation_parity (n : ℕ) :
    (augmentation n).comp (obsParity n) = augmentation n := by
  ext x
  simp [augmentation,obsParity]

theorem odd_augmentation_zero {n : ℕ} (O : Obs n) (ho : obsParity n O = -O) :
    augmentation n O = 0 := by
  have h := congrArg (fun f : Obs n →ₐ[ℂ] ℂ => f O) (augmentation_parity n)
  change augmentation n (obsParity n O) = augmentation n O at h
  rw [ho,map_neg] at h
  linear_combination (-1/2:ℂ)*h

/-- One actual regular/packing output term, retaining label set,
assigned output anchor and physical support. A no-open record is
a scalar-valued gauge function before its good mask. -/
structure RootedOutputRecord (n : ℕ) where
  labels : Finset ℕ
  root : Site n
  support : Finset (Link n)
  short : Bool
  packing : Bool
  short_regular : short=true → packing=false
  noOpen : Bool
  payload : Config n → Obs n
  mask : Config n → ℝ
  mask_nonneg : ∀ U, 0 ≤ mask U
  mask_le_one : ∀ U, mask U ≤ 1
  scalar_payload : noOpen=true → ∀ U,
    payload U = algebraMap ℂ (Obs n) (augmentation n (payload U))

def RootedOutputRecord.extracted {n : ℕ} (R : RootedOutputRecord n) : ℂ :=
  if R.short && R.noOpen then augmentation n (R.payload (flatConfig n)) else 0

def RootedOutputRecord.input {n : ℕ} (R : RootedOutputRecord n) (U : Config n) : Obs n :=
  (R.mask U : ℂ) • R.payload U

/-- The original regular output term χ(f-c). For the records not
selected for extraction it is the unchanged original masked term. -/
def RootedOutputRecord.regular {n : ℕ} (R : RootedOutputRecord n) (U : Config n) : Obs n :=
  (R.mask U : ℂ) • (R.payload U - algebraMap ℂ (Obs n) R.extracted)

/-- Original missing-mask correction −(1−χ)c on the same support.
This term is returned to the exceptional packing, not discarded. -/
def RootedOutputRecord.packingCorrection {n : ℕ} (R : RootedOutputRecord n)
    (U : Config n) : Obs n :=
  -(((1-R.mask U:ℝ):ℂ) • algebraMap ℂ (Obs n) R.extracted)

theorem RootedOutputRecord.exact_split {n : ℕ} (R : RootedOutputRecord n) (U : Config n) :
    R.input U = algebraMap ℂ (Obs n) R.extracted + R.regular U +
      R.packingCorrection U := by
  unfold RootedOutputRecord.input RootedOutputRecord.regular RootedOutputRecord.packingCorrection
  push_cast
  simp only [smul_sub,sub_smul,one_smul]
  abel

theorem RootedOutputRecord.no_extract {n : ℕ} (R : RootedOutputRecord n)
    (h : R.short=false ∨ R.noOpen=false) :
    R.extracted=0 ∧ R.regular=R.input ∧ R.packingCorrection=0 := by
  rcases h with h|h
  all_goals
    have hz : R.extracted=0 := by simp [RootedOutputRecord.extracted,h]
    exact ⟨hz,by funext U; simp [RootedOutputRecord.regular,RootedOutputRecord.input,hz],
      by funext U; simp [RootedOutputRecord.packingCorrection,hz]⟩

/-- The actual extracted short scalar is zero-open, evaluated at
identity independently of the good mask. Its regular scalar
coefficient vanishes there. -/
theorem RootedOutputRecord.extracted_flat_zero {n : ℕ} (R : RootedOutputRecord n)
    (hs : R.short=true) (ho : R.noOpen=true) :
    R.regular (flatConfig n)=0 := by
  simp only [RootedOutputRecord.regular,RootedOutputRecord.extracted,hs,ho,Bool.and_self,
    if_true]
  rw [← R.scalar_payload ho]
  simp

/-- Scalar coefficient cost of the exact decomposition is bounded
by 3 times the unmasked scalar supremum. No negative flag is
forgotten: |χ| and |1−χ| sum to one. -/
theorem RootedOutputRecord.scalar_split_bound {n : ℕ} (R : RootedOutputRecord n)
    (hs : R.short=true) (ho : R.noOpen=true) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ U, ‖augmentation n (R.payload U)‖ ≤ C) (U : Config n) :
    ‖R.extracted‖ + ‖augmentation n (R.regular U)‖ +
      ‖augmentation n (R.packingCorrection U)‖ ≤ 3*C := by
  have h0 : ‖R.extracted‖ ≤ C := by
    unfold RootedOutputRecord.extracted
    simp only [hs,ho,Bool.and_self,if_true]
    exact hbound _
  have hχ := R.mask_nonneg U
  have hχ₁ := R.mask_le_one U
  have hc : 0 ≤ 1-R.mask U := sub_nonneg.mpr hχ₁
  simp only [RootedOutputRecord.regular,RootedOutputRecord.packingCorrection,map_smul,
    map_sub,map_neg,augmentation_scalar,smul_eq_mul,norm_mul,norm_neg,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg hχ,abs_of_nonneg hc]
  have hreg : ‖augmentation n (R.payload U)-R.extracted‖ ≤ C+C :=
    (norm_sub_le _ _).trans (add_le_add (hbound U) h0)
  calc
    _ ≤ C + R.mask U*(C+C) +(1-R.mask U)*C := by
      gcongr
    _ ≤ _ := by nlinarith

/-- Extract the scalar at its literal assigned root and label set
from the original list of output records. Full physical record
support and masks remain present in the residual list. -/
def rootedScalar {n : ℕ} (records : List (RootedOutputRecord n))
    (B : Finset ℕ) (root : Site n) : ℂ :=
  (records.filter (fun R => decide (R.labels=B ∧ R.root=root))).map RootedOutputRecord.extracted |>.sum

theorem rootedScalar_odd_zero {n : ℕ} (records : List (RootedOutputRecord n))
    (w : CalibrationWord) (B : Finset ℕ) (root : Site n) (ho : oddSubset w B)
    (H : ∀ R ∈ records, oddSubset w R.labels →
      obsParity n (R.payload (flatConfig n)) = -R.payload (flatConfig n)) :
    rootedScalar records B root = 0 := by
  unfold rootedScalar
  apply List.sum_eq_zero
  intro z hz
  obtain ⟨R,hR,rfl⟩ := List.mem_map.mp hz
  have hm := List.mem_filter.mp hR
  have he : R.labels=B ∧ R.root=root := of_decide_eq_true hm.2
  have hn := H R hm.1 (he.1.symm ▸ ho)
  unfold RootedOutputRecord.extracted
  split
  · exact odd_augmentation_zero _ hn
  · rfl

/-- Input is now the actual finite ordered step-output record table
of the original connected integration (linear plus nonlinear).
The scalarAtRoot ledger is constructed, not additional free data. -/
structure ActualRootedOutputs (tr : Trajectory) (i q : ℕ) (c : ℕ → ℕ)
    (columns : ℕ → ActualMinColumns) (t h : ℕ → ℝ)
    (profiles : CalibrationProfile → Test) where
  outputs : ∀ N s : ℕ, List (Raw × Test) → List (RootedOutputRecord (tr.size i s))
  odd_payload_parity : ∀ N s w (R : RootedOutputRecord (tr.size i s)),
    R ∈ outputs N s (actualScalarInput tr N q (columns N) (t N) (h N) profiles w) →
      oddSubset w R.labels →
      obsParity (tr.size i s) (R.payload (flatConfig (tr.size i s))) =
        -R.payload (flatConfig (tr.size i s))

def scalarExtraction_of_rootedOutputs {tr : Trajectory} {i q : ℕ} {c : ℕ → ℕ}
    {columns : ℕ → ActualMinColumns} {t h : ℕ → ℝ} {profiles : CalibrationProfile → Test}
    (A : ActualRootedOutputs tr i q c columns t h profiles) :
    ActualScalarExtraction tr i q c columns t h profiles where
  scalarAtRoot N s xs B root := rootedScalar (A.outputs N s xs) B root
  odd_root := by
    intro N s w B root ho
    exact rootedScalar_odd_zero _ w B root ho (A.odd_payload_parity N s w)

end
end ChargeCalibration

#print axioms ChargeCalibration.RootedOutputRecord.exact_split
#print axioms ChargeCalibration.RootedOutputRecord.extracted_flat_zero
#print axioms ChargeCalibration.RootedOutputRecord.scalar_split_bound
#print axioms ChargeCalibration.rootedScalar_odd_zero
