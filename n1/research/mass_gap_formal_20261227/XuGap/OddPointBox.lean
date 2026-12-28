import XuGap.OddRecovery
import XuGap.SpatialJoint

/-!
# The three-dimensional odd box bound directly on the original point operators
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    (X : ContinuumSector S L ι) (e : GapScale) {r : ℝ}
    (b : ContDiffBump (0:Spatial)) (u : ShortSeed r) (i : ι)

variable (f : ContDiffBump (0:ℝ))

def ContinuumSector.oddCost :=
  2 * oddConstant 24 ‖X.oddColumn e i (timeBump f)‖
    ‖X.oddColumn e (X.fields.conjugate i) (timeBump f)‖ spatialKernel

def ContinuumSector.oddFrame (hf : 4*1*f.rOut ≤ 1) (hi : X.fields.parity i = true) :
    OddFrame H (X.oddCost e i f) where
  D := X.oddPoint e i
  cont := X.odd_point_cont e i
  bound := ‖sliceOrigin (originOp (X.fields.form i)) e 0‖
  bounded x := S.transport_bound (oddPlace e x) _
  radius := 24
  M := ‖X.oddColumn e i (timeBump f)‖
  N := ‖X.oddColumn e (X.fields.conjugate i) (timeBump f)‖
  smear := X.oddBand e (bumpSeed f (r := 1) (by linarith)) hi
  P := S.cut e
  contract := (S.cut_band _).contraction
  u := (S.oddCuts X.ground e).forward
  v := (S.oddCuts X.ground e).backward
  f := f
  short := hf
  cov := X.odd_average_identity e i f
  constant := le_rfl

variable (hf : 4*1*f.rOut ≤ 1)
include hf in
theorem ContinuumSector.odd_box (hi : X.fields.parity i = true)
    {d : Fin 3 → ℝ} (hd : ∀ j, 0 < d j) :
    ‖∫ x, boxKernel spatialKernel d 0 x • X.oddPoint e i x‖ ≤
      X.oddCost e i f * Real.sqrt (d 0*d 1*d 2) :=
  (X.oddFrame e i f hf hi).box hd

def unitScale : GapScale := ⟨1,zero_lt_one,le_rfl⟩

theorem ContinuumSector.odd_unit (x : Spatial) :
    X.oddPoint unitScale i x = S.transport (spaceVector x) (originOp (X.fields.form i) 1) := by
  simp only [ContinuumSector.oddPoint,oddPlace,sliceOrigin,fifth,unitScale,inv_one,
    one_smul,Nat.cast_zero,add_zero,one_mul,one_pow,Complex.ofReal_one]

include hf in
theorem ContinuumSector.odd_unit_box (hi : X.fields.parity i = true)
    {d : Fin 3 → ℝ} (hd : ∀ j, 0 < d j) :
    ‖∫ x, boxKernel spatialKernel d 0 x •
      S.transport (spaceVector x) (originOp (X.fields.form i) 1)‖ ≤
      X.oddCost unitScale i f * Real.sqrt (d 0*d 1*d 2) := by
  simpa only [X.odd_unit] using X.odd_box unitScale i f hf hi hd

#print axioms XuGap.ContinuumSector.odd_box
#print axioms XuGap.ContinuumSector.odd_unit
#print axioms XuGap.ContinuumSector.odd_unit_box

end XuGap
