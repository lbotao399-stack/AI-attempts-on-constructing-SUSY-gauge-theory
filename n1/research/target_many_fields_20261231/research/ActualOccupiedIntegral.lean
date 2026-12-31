import NativeCenteredPair
import Paper.Theory

/-! Actual occupied finite integrated bilinear on the same physical fine
gauge law and actual normalized target. A frame can be chosen arbitrarily
on each supported fiber; no measurable frame choice is claimed. Weighted
scalar reads are integrable by pointwise equality to the actual existing
integrable target coefficient with one fixed nonzero orientation sign. -/
namespace Step17Source.Occupied.NativePair
noncomputable section
open Matrix Complex MeasureTheory
open scoped Matrix BigOperators
open XuGap.ActualU2PairParticleHole XuGap.ActualU2LinearParticleHole
open XuGap.ActualU2ActualParticleHoleWick XuGap.ActualU2TopReferenceVacuum
open XuGap.ActualU2PairedTopRecursion XuGap.ActualU2QuaternionicBasis
open Step17Source.Occupied.Native Step17Source.Occupied.Reindex
open Step17Source.Occupied.Orientation Step17Source.Bilinear
variable (N : ℕ+)

abbrev Frame := List (Euc N × Euc N)
abbrev Frames := Paper.GaugeField (N*2) → Frame N

def FrameOnSupport (β : ℝ) (c : Paper.SU2 → ℝ) (L : Frames N) : Prop :=
  ∀ U, Paper.wilsonWeight β c U ≠ 0 →
    GoodPairs (antiunitary N) (occupiedRange N U) (L U)

/-- Choice only at the actual nonzero physical support. Nothing is
asserted about regularity of this choice as a function of U. -/
def chosenFrames (β : ℝ) {c : Paper.SU2 → ℝ} (hc : Paper.IsCutoff c) : Frames N :=
  fun U => if hw : Paper.wilsonWeight β c U ≠ 0 then
    Classical.choose (actual_occupied_paired_basis N β hc U hw) else []

theorem chosenFrames_good (β : ℝ) {c : Paper.SU2 → ℝ} (hc : Paper.IsCutoff c) :
    FrameOnSupport N β c (chosenFrames N β hc) := by
  intro U hw
  unfold chosenFrames
  rw [dif_pos hw]
  exact Classical.choose_spec (actual_occupied_paired_basis N β hc U hw)

def fockVacuumRead (L : Frame N) : ℂ :=
  pairedReferenceBra (nativePlus N.val) (pairedPlusEquiv (nativePlus N.val) (nativePlusEquiv N.val))
    (pairWedge (pairedColumns N L))

def fockPairRead (L : Frame N) (p q : Paper.Component N) : ℂ :=
  Complex.I^2 * pairedReferenceBra (nativePlus N.val)
    (pairedPlusEquiv (nativePlus N.val) (nativePlusEquiv N.val))
    (xLinear (nativePlus N.val) (basisVec (targetPairIndex N p))
      (xLinear (nativePlus N.val) (basisVec (targetPairIndex N q)) (pairWedge (pairedColumns N L))))

def fockBilinearRead (L : Frame N) (x : Paper.Lattice N) (u : Bool) : ℂ :=
  ∑ a, ∑ b, ∑ col : Fin 3, (originalCharge * chiralProjector u) a b *
    fockPairRead N L (x,a,col) (x,b,col)

theorem fockVacuumRead_eq (hEven : Even N.val) (β : ℝ) {c : Paper.SU2 → ℝ}
    (hc : Paper.IsCutoff c) (U : Paper.GaugeField (N*2)) (hw : Paper.wilsonWeight β c U ≠ 0)
    (L : Frame N) (hL : GoodPairs (antiunitary N) (occupiedRange N U) L) :
    fockVacuumRead N L = linkedVacuumRead N U :=
  (original_vacuum_matrix_element N hEven β hc U hw L hL).symm

theorem fockPairRead_eq (hEven : Even N.val) (β : ℝ) {c : Paper.SU2 → ℝ}
    (hc : Paper.IsCutoff c) (U : Paper.GaugeField (N*2)) (hw : Paper.wilsonWeight β c U ≠ 0)
    (L : Frame N) (hL : GoodPairs (antiunitary N) (occupiedRange N U) L)
    (p q : Paper.Component N) :
    fockPairRead N L p q = linkedCenteredPairRead N U p q :=
  (original_centered_pair_matrix_element N hEven β hc U hw L hL p q).symm

theorem fockBilinearRead_eq (hEven : Even N.val) (β : ℝ) {c : Paper.SU2 → ℝ}
    (hc : Paper.IsCutoff c) (U : Paper.GaugeField (N*2)) (hw : Paper.wilsonWeight β c U ≠ 0)
    (L : Frame N) (hL : GoodPairs (antiunitary N) (occupiedRange N U) L)
    (x : Paper.Lattice N) (u : Bool) :
    fockBilinearRead N L x u = linkedCenteredBilinearRead N U x u := by
  unfold fockBilinearRead linkedCenteredBilinearRead
  simp only [fockPairRead_eq N hEven β hc U hw L hL]

/-- Pointwise equality of complete weighted scalar functions even outside
support, regardless of the choice of paired basis. -/
theorem weighted_fock_vacuum_eq (hEven : Even N.val) (β : ℝ) {c : Paper.SU2 → ℝ}
    (hc : Paper.IsCutoff c) (L : Frames N) (hL : FrameOnSupport N β c L) :
    (fun U => (Paper.wilsonWeight β c U : ℂ)*fockVacuumRead N (L U)) =
      fun U => (Paper.wilsonWeight β c U : ℂ)*linkedVacuumRead N U := by
  funext U
  by_cases hw:Paper.wilsonWeight β c U=0
  · simp [hw]
  · rw [fockVacuumRead_eq N hEven β hc U hw (L U) (hL U hw)]

theorem weighted_fock_bilinear_eq (hEven : Even N.val) (β : ℝ) {c : Paper.SU2 → ℝ}
    (hc : Paper.IsCutoff c) (L : Frames N) (hL : FrameOnSupport N β c L)
    (x : Paper.Lattice N) (u : Bool) :
    (fun U => (Paper.wilsonWeight β c U : ℂ)*fockBilinearRead N (L U) x u) =
      fun U => (Paper.wilsonWeight β c U : ℂ)*linkedCenteredBilinearRead N U x u := by
  funext U
  by_cases hw:Paper.wilsonWeight β c U=0
  · simp [hw]
  · rw [fockBilinearRead_eq N hEven β hc U hw (L U) (hL U hw)]

def fockVacuumIntegral (β : ℝ) (c : Paper.SU2 → ℝ) (L : Frames N) : ℂ :=
  ∫ U, (Paper.wilsonWeight β c U : ℂ)*fockVacuumRead N (L U) ∂Paper.gaugeMeasure (N*2)

def fockBilinearIntegral (β : ℝ) (c : Paper.SU2 → ℝ) (L : Frames N)
    (x : Paper.Lattice N) (u : Bool) : ℂ :=
  ∫ U, (Paper.wilsonWeight β c U : ℂ)*fockBilinearRead N (L U) x u ∂Paper.gaugeMeasure (N*2)

theorem fockVacuumIntegral_eq (hEven : Even N.val) (β : ℝ) {c : Paper.SU2 → ℝ}
    (hc : Paper.IsCutoff c) (L : Frames N) (hL : FrameOnSupport N β c L) :
    fockVacuumIntegral N β c L = linkedVacuumIntegral N β c := by
  unfold fockVacuumIntegral linkedVacuumIntegral
  rw [weighted_fock_vacuum_eq N hEven β hc L hL]

theorem fockBilinearIntegral_eq (hEven : Even N.val) (β : ℝ) {c : Paper.SU2 → ℝ}
    (hc : Paper.IsCutoff c) (L : Frames N) (hL : FrameOnSupport N β c L)
    (x : Paper.Lattice N) (u : Bool) :
    fockBilinearIntegral N β c L x u = linkedBilinearIntegral N β c x u := by
  unfold fockBilinearIntegral linkedBilinearIntegral
  rw [weighted_fock_bilinear_eq N hEven β hc L hL]

theorem fockVacuumIntegral_ne (hEven : Even N.val) (β : ℝ) {c : Paper.SU2 → ℝ}
    (hc : Paper.IsCutoff c) (L : Frames N) (hL : FrameOnSupport N β c L) :
    fockVacuumIntegral N β c L ≠ 0 := by
  rw [fockVacuumIntegral_eq N hEven β hc L hL]
  exact linked_vacuum_ne N β hc

/-- The literal Target expectation is the actual occupied X read on its
own fine measure and one nonzero signed integrated vacuum, independent
of the paired frame at each gauge field. -/
theorem literal_occupied_bilinear_normalized (hEven : Even N.val) (β : ℝ) {c : Paper.SU2 → ℝ}
    (hc : Paper.IsCutoff c) (L : Frames N) (hL : FrameOnSupport N β c L)
    (x : Paper.Lattice N) (u : Bool) :
    Paper.expectation β c (fun U => Paper.latticeField x U (.bilinear u)) =
      fockBilinearIntegral N β c L x u / fockVacuumIntegral N β c L := by
  rw [fockBilinearIntegral_eq N hEven β hc L hL,fockVacuumIntegral_eq N hEven β hc L hL,
    literal_bilinear_normalized N β hc]

def targetKernel (U : Paper.GaugeField (N*2)) : Paper.FieldOp N :=
  Paper.onSpin Paper.chargeConj * Paper.overlap (Paper.opposite N) (Paper.fermionLinks U)

/-- Actual bounded constant source on the existing owner measure and
finite functional, not an assumption about an arbitrary frame. -/
theorem target_constant_integrable (β : ℝ) {c : Paper.SU2 → ℝ}
    (hc : Paper.IsCutoff c) (A : Paper.Grassmann N) :
    Integrable (fun U => (Paper.wilsonWeight β c U : ℂ) *
      Paper.berezin (Paper.gaussian (targetKernel N U) * A)) (Paper.gaugeMeasure (N*2)) :=
  (Paper.lattice (Paper.opposite N) (Paper.wilsonFamily N β hc)).integrable_tame (Paper.tame_const A)

theorem target_vacuum_phase (U : Paper.GaugeField (N*2)) :
    Paper.berezin (Paper.gaussian (targetKernel N U)) =
      Paper.berezin (Paper.gaussian (originalKernel U)) := by
  have e := berezin_phaseMap (Paper.gaussian (targetKernel N U))
  rw [phaseMap_gaussian] at e
  change _ = _ at e
  rw [show -(targetKernel N U)=originalKernel U from (originalKernel_eq U).symm] at e
  exact e.symm

theorem target_bilinear_phase (U : Paper.GaugeField (N*2)) (x : Paper.Lattice N) (u : Bool) :
    Paper.berezin (Paper.gaussian (targetKernel N U) * Paper.latticeField x U (.bilinear u)) =
      Paper.berezin (Paper.gaussian (originalKernel U) * originalCenteredBilinear x u) := by
  have e := berezin_phaseMap (Paper.gaussian (targetKernel N U) * Paper.latticeField x U (.bilinear u))
  rw [map_mul,phaseMap_gaussian,phaseMap_centeredBilinear,
    show -(targetKernel N U)=originalKernel U from (originalKernel_eq U).symm] at e
  exact e.symm

/-- The weighted scalar of any admitted frame is the original actual
target integrand times the SAME fixed inverse sign. This proves scalar
integrability without needing a measurable map into frames or kets. -/
theorem fock_vacuum_integrable (hEven : Even N.val) (β : ℝ) {c : Paper.SU2 → ℝ}
    (hc : Paper.IsCutoff c) (L : Frames N) (hL : FrameOnSupport N β c L) :
    Integrable (fun U => (Paper.wilsonWeight β c U : ℂ)*fockVacuumRead N (L U)) (Paper.gaugeMeasure (N*2)) := by
  have hi := target_constant_integrable N β hc 1
  refine (hi.const_mul (orientationSign N)⁻¹).congr (ae_of_all _ fun U => ?_)
  by_cases hw : Paper.wilsonWeight β c U=0
  · simp [hw]
  · change (orientationSign N)⁻¹ * ((Paper.wilsonWeight β c U:ℂ) *
      Paper.berezin (Paper.gaussian (targetKernel N U) * 1)) =
      (Paper.wilsonWeight β c U:ℂ)*fockVacuumRead N (L U)
    rw [mul_one,target_vacuum_phase,actual_raw_vacuum N β hc U hw,
      fockVacuumRead_eq N hEven β hc U hw (L U) (hL U hw),linkedVacuumRead]
    field_simp [orientationSign_ne N]

theorem fock_bilinear_integrable (hEven : Even N.val) (β : ℝ) {c : Paper.SU2 → ℝ}
    (hc : Paper.IsCutoff c) (L : Frames N) (hL : FrameOnSupport N β c L)
    (x : Paper.Lattice N) (u : Bool) :
    Integrable (fun U => (Paper.wilsonWeight β c U : ℂ)*fockBilinearRead N (L U) x u) (Paper.gaugeMeasure (N*2)) := by
  have hi := target_constant_integrable N β hc (Paper.latticeField x (Paper.trivialField (N*2)) (.bilinear u))
  refine (hi.const_mul (orientationSign N)⁻¹).congr (ae_of_all _ fun U => ?_)
  by_cases hw : Paper.wilsonWeight β c U=0
  · simp [hw]
  · change (orientationSign N)⁻¹ * ((Paper.wilsonWeight β c U:ℂ) *
      Paper.berezin (Paper.gaussian (targetKernel N U) * Paper.latticeField x U (.bilinear u))) =
      (Paper.wilsonWeight β c U:ℂ)*fockBilinearRead N (L U) x u
    rw [target_bilinear_phase,actual_centered_bilinear N β hc U hw,
      fockBilinearRead_eq N hEven β hc U hw (L U) (hL U hw)]
    field_simp [orientationSign_ne N]

/-- A single actual finite physical theorem: explicit even side and
admitted fine cutoff, a common chosen frame function, integrable scalar
vacuum and every local centered bilinear, common nonzero vacuum, exact
literal Target normalized correlation at the bilinear level. -/
theorem actual_finite_occupied_bilinear (hEven : Even N.val) (β : ℝ) {c : Paper.SU2 → ℝ}
    (hc : Paper.IsCutoff c) :
    ∃ L : Frames N, FrameOnSupport N β c L ∧
      Integrable (fun U => (Paper.wilsonWeight β c U : ℂ)*fockVacuumRead N (L U)) (Paper.gaugeMeasure (N*2)) ∧
      fockVacuumIntegral N β c L ≠ 0 ∧
      ∀ x u, Integrable (fun U => (Paper.wilsonWeight β c U : ℂ)*fockBilinearRead N (L U) x u) (Paper.gaugeMeasure (N*2)) ∧
        Paper.expectation β c (fun U => Paper.latticeField x U (.bilinear u)) =
          fockBilinearIntegral N β c L x u / fockVacuumIntegral N β c L := by
  let L := chosenFrames N β hc
  have hL := chosenFrames_good N β hc
  exact ⟨L,hL,fock_vacuum_integrable N hEven β hc L hL,fockVacuumIntegral_ne N hEven β hc L hL,
    fun x u => ⟨fock_bilinear_integrable N hEven β hc L hL x u,
      literal_occupied_bilinear_normalized N hEven β hc L hL x u⟩⟩

end
end Step17Source.Occupied.NativePair
#print axioms Step17Source.Occupied.NativePair.chosenFrames_good
#print axioms Step17Source.Occupied.NativePair.fockVacuumRead_eq
#print axioms Step17Source.Occupied.NativePair.fockPairRead_eq
#print axioms Step17Source.Occupied.NativePair.fockBilinearRead_eq
#print axioms Step17Source.Occupied.NativePair.weighted_fock_vacuum_eq
#print axioms Step17Source.Occupied.NativePair.weighted_fock_bilinear_eq
#print axioms Step17Source.Occupied.NativePair.fockVacuumIntegral_eq
#print axioms Step17Source.Occupied.NativePair.fockBilinearIntegral_eq
#print axioms Step17Source.Occupied.NativePair.fockVacuumIntegral_ne
#print axioms Step17Source.Occupied.NativePair.literal_occupied_bilinear_normalized
#print axioms Step17Source.Occupied.NativePair.target_constant_integrable
#print axioms Step17Source.Occupied.NativePair.target_vacuum_phase
#print axioms Step17Source.Occupied.NativePair.target_bilinear_phase
#print axioms Step17Source.Occupied.NativePair.fock_vacuum_integrable
#print axioms Step17Source.Occupied.NativePair.fock_bilinear_integrable
#print axioms Step17Source.Occupied.NativePair.actual_finite_occupied_bilinear
