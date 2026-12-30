import FiniteCoefficientLimits

/-! Connect the actual finite scalar exponent assignment and its correction
identity to the prior physical canonical product-profile receiver.
No free E, anchored law, E parity, reflection or factorization hypothesis
is left. The actual physical C/PC, common coefficient limits, diagonal
property and physical D reflection remain named source obligations. -/
set_option autoImplicit false
noncomputable section
namespace Step17Prep.Exponent
open Step17Prep.Subset Filter
open scoped Topology
variable {L : Type}

/-- Physical source (2),(5),(6): old C and averaged PC are the subtracted scalar
exponents, Zns the same un-subtracted source polynomial. This finite record
requires their even positive-degree nature, not normalization/positivity
of an arbitrary auxiliary observation. The averaging construction/physical
identification is still a supplier. -/
structure FiniteScalarSource (grade : L → Bool) where
  C : Coeff L
  PC : Coeff L
  Zns : Coeff L
  c0 : C []=0
  pc0 : PC []=0
  cEven : EvenCoeff grade C
  pcEven : EvenCoeff grade PC

namespace FiniteScalarSource
variable {grade : L → Bool} (s : FiniteScalarSource grade)
def delta : Coeff L := s.C-s.PC
def oldSource : Coeff L := conv grade (actualExp grade (-s.C)) s.Zns
def newSource : Coeff L := conv grade (actualExp grade (-s.PC)) s.Zns

theorem delta_zero : s.delta []=0 := by simp [delta,s.c0,s.pc0]
theorem delta_even : EvenCoeff grade s.delta := even_sub grade s.C s.PC s.cEven s.pcEven

/-- Exactly the finite source replacement identity, on the same Zns. -/
theorem correction_identity : s.newSource = conv grade (actualExp grade s.delta) s.oldSource :=
  finite_source_correction grade s.C s.PC s.Zns s.c0 s.pc0 s.cEven s.pcEven
end FiniteScalarSource

/-- One common selected finite-source assignment, fixed period then cutoff;
the following limits are the actual source suppliers from Translations (7),
not analytically constructed here. At this level all are product-profile
coefficients. -/
structure TwoStageScalarLimits (grade : L → Bool) (D Z Zbar : Coeff L) where
  cutoff : ℕ → ℕ → FiniteScalarSource grade
  perD : ℕ → Coeff L
  perZ : ℕ → Coeff L
  perBar : ℕ → Coeff L
  dcut : ∀ p w, Tendsto (fun n => (cutoff p n).delta w) atTop (𝓝 (perD p w))
  zcut : ∀ p w, Tendsto (fun n => (cutoff p n).oldSource w) atTop (𝓝 (perZ p w))
  bcut : ∀ p w, Tendsto (fun n => (cutoff p n).newSource w) atTop (𝓝 (perBar p w))
  dvol : ∀ w, Tendsto (fun p => perD p w) atTop (𝓝 (D w))
  zvol : ∀ w, Tendsto (fun p => perZ p w) atTop (𝓝 (Z w))
  bvol : ∀ w, Tendsto (fun p => perBar p w) atTop (𝓝 (Zbar w))

namespace TwoStageScalarLimits
variable {grade : L → Bool} {D Z Zbar : Coeff L} (s : TwoStageScalarLimits grade D Z Zbar)
include s

theorem period_identity (p : ℕ) : s.perBar p = conv grade (actualExp grade (s.perD p)) (s.perZ p) :=
  source_identity_limit grade (s.perD p) (s.perZ p) (s.perBar p)
    (fun n => (s.cutoff p n).delta) (fun n => (s.cutoff p n).oldSource) (fun n => (s.cutoff p n).newSource)
    (s.dcut p) (s.zcut p) (s.bcut p) (fun n => (s.cutoff p n).correction_identity)

/-- The exact finite identity passes first cutoff then volume on this same
record, not a separate independently selected limit. -/
theorem limit_identity : Zbar = conv grade (actualExp grade D) Z :=
  source_identity_limit grade D Z Zbar s.perD s.perZ s.perBar s.dvol s.zvol s.bvol s.period_identity

/-- Unit of the exponent and evenness survive the same actual limits. -/
theorem limitD_zero : D []=0 := by
  have hp (p : ℕ) : s.perD p []=0 := by
    have he : (fun n => (s.cutoff p n).delta []) = (fun _ : ℕ => (0:ℂ)) :=
      funext fun n => (s.cutoff p n).delta_zero
    have h := s.dcut p []
    rw [he] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have h := s.dvol []
  rw [show (fun p => s.perD p []) = (fun _ : ℕ => (0:ℂ)) from funext hp] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem limitD_even : EvenCoeff grade D := by
  intro w hw
  by_contra hodd
  apply hw
  have hp (p : ℕ) : s.perD p w = 0 := by
    have he : (fun n => (s.cutoff p n).delta w) = (fun _ : ℕ => (0:ℂ)) := by
      funext n
      by_contra hne
      exact hodd ((s.cutoff p n).delta_even w hne)
    have h := s.dcut p w
    rw [he] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have h := s.dvol w
  rw [show (fun p => s.perD p w) = (fun _ : ℕ => (0:ℂ)) from funext hp] at h
  exact tendsto_nhds_unique h tendsto_const_nhds
end TwoStageScalarLimits

#print axioms FiniteScalarSource.correction_identity
#print axioms TwoStageScalarLimits.period_identity
#print axioms TwoStageScalarLimits.limit_identity
#print axioms TwoStageScalarLimits.limitD_zero
#print axioms TwoStageScalarLimits.limitD_even
end Step17Prep.Exponent

namespace Step17Prep.Product
open Step18.Canonical Step17Prep.Subset Step17Prep.Exponent YM.Analysis

/-- The actual coefficient assignment fixes the empty-word correction. -/
theorem actualExp_HA (axis : Fin 4) (u : ℝ) (D : Coeff Letter) :
    canonicalCorrection (actualExp grade D) (empty axis u) = Finsupp.single (emptyHalfWord axis u) 1 :=
  canonicalProductHA axis u _ (actualExp_unit grade D)

/-- Instantiate actual canonical product (9) with the literal finite
exponential. The E coefficient is no longer a supplied map. -/
theorem actualExp_Hid (S S' : Hierarchy) (axis : Fin 4) (u : ℝ)
    (D : Coeff Letter) (w v : Half axis u)
    (hconv : ProductScalarConvolution S S' (actualExp grade D))
    (hzero : D []=0) (heven : EvenCoeff grade D) (hdiag : DiagonalExponent D)
    (hreflection : Reflects (reflectLetter axis u) D) :
    halfGram S' actualJointTensor targetLabelReflection axis u (toHalf w) (toHalf v) =
      pairForm (halfGram S actualJointTensor targetLabelReflection axis u)
        (canonicalCorrection (actualExp grade D) w) (canonicalCorrection (actualExp grade D) v) :=
  actualProductHid S S' axis u _ w v hconv (actualExp_even grade D hzero heven)
    (actualExp_reflects grade _ (reflectLetter_grade axis u) D heven hreflection)
    (actualFactorE D _ hdiag (actualExp_anchor grade D hzero heven) w v)

/-- Product-profile PSD with the literal exponential; no independent E or
anchor law, E symmetry or factorization assumptions. -/
theorem actualExp_PSD (S S' : Hierarchy) (axis : Fin 4) (u : ℝ) (D : Coeff Letter)
    (hpos : NNKernel (halfGram S actualJointTensor targetLabelReflection axis u))
    (hconv : ProductScalarConvolution S S' (actualExp grade D))
    (hzero : D []=0) (heven : EvenCoeff grade D) (hdiag : DiagonalExponent D)
    (hreflection : Reflects (reflectLetter axis u) D) :
    NNKernel (fun w v : Half axis u =>
      halfGram S' actualJointTensor targetLabelReflection axis u (toHalf w) (toHalf v)) :=
  actualProductPSD_ofExponent S S' axis u D _ hpos hconv hdiag heven
    (actualExp_anchor grade D hzero heven)
    (actualExp_reflects grade _ (reflectLetter_grade axis u) D heven hreflection)

/-- Actual source and corrected source product profiles arise as the shared
cutoff/volume limits of the finite replacement record. Then the convolution
needed in the product-specific physical receiver is a theorem. -/
theorem actualProductConvolution_limit (S S' : Hierarchy) (D : Coeff Letter)
    (s : TwoStageScalarLimits grade D (wordEval S) (wordEval S')) :
    ProductScalarConvolution S S' (actualExp grade D) := fun w => congrFun s.limit_identity w

/-- Final bounded actual product-profile correction receiver: only the old
canonical PSD, actual scalar finite replacement and common limits, D diagonal
support and physical D reflection are required. Actual exp coefficients,
anchor law, unit, parity, conjugacy, factorization and source convolution are
proved in this finite product-profile consumer. No arbitrary-joint extension. -/
theorem actualExp_PSD_from_limits (S S' : Hierarchy) (axis : Fin 4) (u : ℝ) (D : Coeff Letter)
    (hpos : NNKernel (halfGram S actualJointTensor targetLabelReflection axis u))
    (s : TwoStageScalarLimits grade D (wordEval S) (wordEval S'))
    (hdiag : DiagonalExponent D) (hreflection : Reflects (reflectLetter axis u) D) :
    NNKernel (fun w v : Half axis u =>
      halfGram S' actualJointTensor targetLabelReflection axis u (toHalf w) (toHalf v)) :=
  actualExp_PSD S S' axis u D hpos (actualProductConvolution_limit S S' D s)
    s.limitD_zero s.limitD_even hdiag hreflection

#print axioms actualExp_HA
#print axioms actualExp_Hid
#print axioms actualExp_PSD
#print axioms actualProductConvolution_limit
#print axioms actualExp_PSD_from_limits
end Step17Prep.Product
