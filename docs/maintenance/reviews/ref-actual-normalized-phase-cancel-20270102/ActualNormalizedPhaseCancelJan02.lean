import LiteralWordOldFock

/-! Actual normalized phase cancellation does not require the separately
normalized absolute target mass orientation. Candidate source; no replay. -/
set_option autoImplicit false
noncomputable section
namespace Paper.LiteralWordOldFock
open Matrix Complex MeasureTheory
open Step17Source.Bilinear Step17Source.Occupied.Reindex
open Step17Source.Occupied.Orientation Step17Source.Occupied.Native
open Step17Source.Occupied.NativePair
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU2PairParticleHole XuGap.ActualU2FieldExteriorRepresentation
open XuGap.ActualU2ActualParticleHoleWick XuGap.ActualU2QuaternionicBasis
open XuGap.ActualU2TopReferenceVacuum
open scoped BigOperators
variable (N : ℕ+)
/-- Literal ordered word at the physical opposite cut is exactly the
old paired raw matrix element in its direct literal convention.
The two i^k factors are applied once each and cancel for even k;
odd degree vanishes by the actual finite Grassmann top degree
and the original signed Fock theorem. The original orientationSign appears once for every full raw word. No equality to massIntegral is assumed. -/
theorem literal_word_old_undivided_jan02 (hEven : Even N.val)
    (β : ℝ) {c : Paper.SU2→ℝ} (hc : Paper.IsCutoff c)
    (U : Paper.GaugeField (N*2)) (hw : Paper.wilsonWeight β c U≠0)
    (L : List (Euc N×Euc N)) (hL : GoodPairs (antiunitary N) (occupiedRange N U) L)
    {k : ℕ} (f : Fin k → SourceSlot N → ℂ) :
    Paper.berezin (Paper.gaussian (Paper.onSpin Paper.chargeConj *
      Paper.overlap (targetCut N) (Paper.fermionLinks U)) *
        ExteriorAlgebra.ιMulti ℂ k (targetRows N f)) =
      orientationSign N * oldFockRead N L f := by
  let A := Paper.onSpin Paper.chargeConj *
    Paper.overlap (targetCut N) (Paper.fermionLinks U)
  let F := ExteriorAlgebra.ιMulti ℂ k (targetRows N f)
  have hphase := berezin_phaseMap (Paper.gaussian A*F)
  rw [map_mul,phaseMap_gaussian] at hphase
  have hkernel : -A=originalKernel U := (originalKernel_eq U).symm
  rw [hkernel] at hphase
  change Paper.berezin (Paper.gaussian (originalKernel U) *
      phaseMap N (ExteriorAlgebra.ιMulti ℂ k (targetRows N f))) = _ at hphase
  rw [phaseMap_ordered,mul_smul_comm,map_smul,smul_eq_mul,actual_raw_word N β hc U hw f] at hphase
  have hfock := original_raw_forward_matrix_element N hEven β hc U hw L hL f
  change fieldWord (linkedConfig N U) masslessTuning k f =
    Complex.I^k*oldFockRead N L f at hfock
  rw [hfock] at hphase
  change Paper.berezin (Paper.gaussian A*F)=_
  rw [←hphase]
  by_cases hk : Even k
  · obtain ⟨r,hr⟩:=hk
    have he : k=2*r := by omega
    have hi : Complex.I^k*Complex.I^k=1 := by
      rw [←pow_add,he,show 2*r+2*r=4*r by omega,pow_mul,Complex.I_pow_four,one_pow]
    calc
      _ = orientationSign N * ((Complex.I^k*Complex.I^k)*oldFockRead N L f) := by ring
      _ = _ := by rw [hi,one_mul]
  · have hinvalid : ¬(k≤slotCount N.val ∧ (slotCount N.val-k)%2=0) := by
      intro h
      have hh:slotCount N.val=2*(6*N.val^4) := by rw [slotCount_eq]; ring
      have hr : k+2*((slotCount N.val-k)/2)=slotCount N.val := by omega
      apply hk
      refine ⟨6*N.val^4-(slotCount N.val-k)/2,?_⟩
      omega
    have hz : fieldWord (linkedConfig N U) masslessTuning k f=0 := by
      unfold fieldWord
      exact Step17Source.Occupied.Flat.source_word_invalid _ _ _ _ hinvalid
    rw [hz] at hfock
    have h0 : oldFockRead N L f=0 :=
      (mul_eq_zero.mp hfock.symm).resolve_left (pow_ne_zero _ Complex.I_ne_zero)
    simp [h0]

/-- Integrated undivided physical comparison on the literal original c.
J is the actual full physical Fock evaluator; the equality on nonzero
support must be supplied for every marked word in its fixed convention. -/
theorem actual_lattice_integral_common_phase_jan02 (β : ℝ) (c : Paper.SU2 → ℝ)
    (F : Paper.GaugeField (N*2) → Paper.Grassmann N)
    (J : Paper.GaugeField (N*2) → ℂ)
    (h : ∀ U, Paper.wilsonWeight β c U ≠ 0 →
       Paper.berezin (Paper.gaussian (Paper.onSpin Paper.chargeConj *
         Paper.overlap (targetCut N) (Paper.fermionLinks U)) * F U)
        = orientationSign N * J U) :
    Paper.latticeIntegral β c F =
      (∫ U, (Paper.wilsonWeight β c U : ℂ) * J U ∂Paper.gaugeMeasure (N*2)) *
        orientationSign N := by
  unfold Paper.latticeIntegral
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  by_cases hu : Paper.wilsonWeight β c U = 0
  · simp [hu]
  · change (Paper.wilsonWeight β c U : ℂ) *
      Paper.berezin (Paper.gaussian (Paper.onSpin Paper.chargeConj *
        Paper.overlap (targetCut N) (Paper.fermionLinks U)) * F U) = _
    rw [h U hu]; ring

/-- The SAME finite physical denominator cancels the common orientation
even if absolute normalization to massIntegral has not yet been shown. -/
theorem actual_expectation_common_phase_jan02 (β : ℝ) (c : Paper.SU2 → ℝ)
    (F : Paper.GaugeField (N*2) → Paper.Grassmann N)
    (J J0 : Paper.GaugeField (N*2) → ℂ)
    (h : ∀ U, Paper.wilsonWeight β c U ≠ 0 →
       Paper.berezin (Paper.gaussian (Paper.onSpin Paper.chargeConj *
         Paper.overlap (targetCut N) (Paper.fermionLinks U)) * F U)
        = orientationSign N * J U)
    (h0 : ∀ U, Paper.wilsonWeight β c U ≠ 0 →
       Paper.berezin (Paper.gaussian (Paper.onSpin Paper.chargeConj *
         Paper.overlap (targetCut N) (Paper.fermionLinks U)) * 1)
        = orientationSign N * J0 U) :
    Paper.expectation β c F =
      (∫ U, (Paper.wilsonWeight β c U : ℂ) * J U ∂Paper.gaugeMeasure (N*2)) /
      (∫ U, (Paper.wilsonWeight β c U : ℂ) * J0 U ∂Paper.gaugeMeasure (N*2)) := by
  unfold Paper.expectation
  rw [actual_lattice_integral_common_phase_jan02 N β c F J h,
      actual_lattice_integral_common_phase_jan02 N β c (fun _ => 1) J0 h0]
  exact mul_div_mul_right _ _ (orientationSign_ne N)

end Paper.LiteralWordOldFock

#print axioms Paper.LiteralWordOldFock.literal_word_old_undivided_jan02
#print axioms Paper.LiteralWordOldFock.actual_lattice_integral_common_phase_jan02
#print axioms Paper.LiteralWordOldFock.actual_expectation_common_phase_jan02
