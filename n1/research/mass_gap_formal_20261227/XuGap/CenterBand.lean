import XuGap.PointCenter
import XuGap.InteriorBands
import XuGap.InteriorVacuumShift
import XuGap.PhysicalPoint

/-!
# No zero-transfer term on the actual positive energy bands
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap ContDiff ENat
namespace XuGap

variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  {R : UnitResolution H} (X : ContinuumSector S L ι)

variable {i : ι} {E : ℝ} {x : Momentum}

theorem ContinuumSector.full_element (he : 0 ≤ E) (i : ι) (x : Momentum) (u v : H) :
    ⟪u,S.fullShift E x (originOp (X.fields.form i) E) v⟫_ℂ =
    (X.fields.form i).read x ((S.input E).includeBand u) ((S.input E).includeBand v) := by
  have a (w : H) : (S.input E).includeBand (S.move (-x) w) =
      S.translate (-x) ((S.input E).includeBand w) :=
    Subtype.ext (DFunLike.congr_fun (S.U_cut _ _).symm.eq w)
  rw [S.fullShift_apply he,compressed,originOp,physicalPoint_nested _ le_rfl,
    S.transport_inner,physicalPoint_element,a,a,X.read_origin]

def ContinuumSector.centerBand (hi : X.fields.parity i = false)
    (hz : (X.fields.form i).read 0 X.fields.vacuum X.fields.vacuum = 0) (he : 0 ≤ E) :
    CenteredBand X.translations (X.fields.form i)
      (fun x => S.fullShift E x (originOp (X.fields.form i) E)) where
  field := X.pointCenter i hi hz
  regular := S.full_regular he _
  left := (S.input E).includeBand
  right := (S.input E).includeBand
  realize := X.full_element he i

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet X.fields.susy V τ} {C : MultipletChart X F}

variable {X}

theorem MultipletChart.full_zero (C : MultipletChart X F) (s : V) (he : 0 ≤ E) :
    S.fullShift E 0 (C.full s E) = C.full s E := by
  rw [S.fullShift_apply he,S.transport_zero,compressed,C.split,mul_add,add_mul]
  exact congrArg₂ (· + ·) (physicalPoint_nested (X.fields.form (C.label false s)) le_rfl 0)
    (physicalPoint_nested (X.fields.form (C.label true s)) le_rfl 0)

variable {v : V}

theorem MultipletChart.HasParity.centered (h : C.HasParity false v)
    (hi : X.fields.parity (C.label false v) = false)
    (hz : (X.fields.form (C.label false v)).read 0 X.fields.vacuum X.fields.vacuum = 0)
    (he : 0 ≤ E) :
    Nonempty (CenteredBand X.translations (X.fields.form (C.label false v))
      (fun x => S.fullShift E x (C.full v E))) := by
  rw [C.single h.1]
  exact ⟨X.centerBand hi hz he⟩

#print axioms XuGap.ContinuumSector.full_element
#print axioms XuGap.MultipletChart.full_zero
#print axioms XuGap.MultipletChart.HasParity.centered

end XuGap
