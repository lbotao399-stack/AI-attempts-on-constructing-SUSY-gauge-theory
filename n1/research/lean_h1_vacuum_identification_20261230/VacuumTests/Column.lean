import VacuumTests.Parity
import XuGap.EuclideanInsert
import XuGap.StrongMoments
import XuGap.VacuumCut

/-! A single original Euclidean insertion on the vacuum gives every vacuum matrix element at the origin. No zero-energy limit of fields is taken. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.VacuumTests

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι}

theorem buffer_vacuum (Z : ContinuumSector J Λ ι) :
    J.buffered Z.fields.vacuum = Z.fields.vacuum := by
  have h : undoBuffer 0 = energySymbol 0 := by
    funext p
    simp [undoBuffer,min_eq_right (le_max_right p.1 0)]
  have e := J.buffered_cut 0 Z.fields.vacuum
  rw [h,show J.read (energySymbol 0) = J.cut 0 from rfl,Z.ground] at e
  exact e.trans (Subtype.ext Z.ground)

def column (Z : ContinuumSector J Λ ι) (i : ι) : H :=
  euclideanInsert (Z.fields.form i) 0 Z.fields.vacuum

theorem column_element (Z : ContinuumSector J Λ ι) (i : ι) (x : H) :
    ⟪x,column Z i⟫_ℂ = (Z.fields.form i).read 0 (J.buffered x) Z.fields.vacuum := by
  rw [column,euclideanInsert_element,buffer_vacuum]

theorem column_approx (Z : ContinuumSector J Λ ι) (i : ι) (x : J.resolution.smooth) :
    Tendsto (fun n : ℕ => ⟪J.read (undoBuffer n) x,column Z i⟫_ℂ) atTop
      (𝓝 ((Z.fields.form i).read 0 x Z.fields.vacuum)) := by
  refine (J.form_limit tendsto_natCast_atTop_atTop (Z.fields.form i) 0
    x Z.fields.vacuum).congr' ?_
  filter_upwards with n
  rw [column_element,J.buffered_cut,
    show (J.input n).includeBand Z.fields.vacuum = Z.fields.vacuum from
      Subtype.ext (J.cut_ground Z.ground (Nat.cast_nonneg n))]

#print axioms XuGap.VacuumTests.buffer_vacuum
#print axioms XuGap.VacuumTests.column
#print axioms XuGap.VacuumTests.column_element
#print axioms XuGap.VacuumTests.column_approx

end XuGap.VacuumTests
