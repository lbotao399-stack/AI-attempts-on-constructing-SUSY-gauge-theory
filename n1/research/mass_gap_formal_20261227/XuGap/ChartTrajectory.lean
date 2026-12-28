import XuGap.SectorCenter
import XuGap.PhysicalPoint
import XuGap.PointEvaluation

/-!
# Zero transfer and the physical band of a chart field
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}


variable {C} {p : Bool} {s f : V} {j : ℝ} {u v : WeylPair}
  {T : SpinFrame Z u v} {m n : ℕ}

def MultipletChart.mean (C : MultipletChart Z F) : V →ₗ[ℂ] ℂ :=
  C.formAt Z.fields.vacuum Z.fields.vacuum

def MultipletChart.trajectory (C : MultipletChart Z F) (e : GapScale) :
    V →ₗ[ℂ] Momentum → H →L[ℂ] H where
  toFun v x := Z.shell.shift e x (C.full v e)
  map_add' v w := by ext1; simp
  map_smul' c v := by ext1; simp

theorem MultipletChart.trajectory_slice (C : MultipletChart Z F) (s : V) :
    C.trajectory e s = sliceTranslate J physicalUnit (C.full s) e :=
  (Z.reference_orbit _ e.prop.1).symm

theorem MultipletChart.trajectory_move (C : MultipletChart Z F) (s : V) :
    C.trajectory e s = J.moving (C.full s e) e 1 := by
  rw [C.trajectory_slice]
  simp only [sliceTranslate,physicalUnit,inv_one,mul_one]

theorem MultipletChart.trajectory_zero (C : MultipletChart Z F) (s : V) :
    C.trajectory e s 0 = C.full s e := by
  rw [C.trajectory_move,JointSpectrum.moving,smul_zero,C.nested le_rfl,J.transport_zero]

def MultipletChart.trajectory_band (C : MultipletChart Z F) (s : V) :
    TransferBand e (C.trajectory e s) :=
  Classical.choice (by
    rw [C.trajectory_move]
    simpa only [one_mul] using J.transfers (C.full s e) e.prop.1.le zero_le_one)

theorem MultipletChart.mean_entry (C : MultipletChart Z F) (s : V) {c : ℝ} (hc : 0 ≤ c) :
    ⟪(Z.fields.vacuum:H),C.full s c Z.fields.vacuum⟫_ℂ = C.mean s := by
  have hv : (J.input c).includeBand Z.fields.vacuum = Z.fields.vacuum :=
    Subtype.ext (J.cut_ground Z.ground hc)
  change ⟪_,C.vacuumVector c s⟫_ℂ = _
  rw [C.vacuum_entry hc,hv]
  rfl

theorem SingleParity.zero_entry (a : SingleParity F p s) (h : C.mean s = 0) :
    (Z.fields.form (C.label p s)).read 0 Z.fields.vacuum Z.fields.vacuum = 0 := by
  have hv : (J.input 0).includeBand Z.fields.vacuum = Z.fields.vacuum :=
    Subtype.ext Z.ground
  have k := (C.mean_entry s le_rfl).trans h
  rw [C.single a] at k
  change ⟪(Z.fields.vacuum:H),physicalPoint (Z.fields.form (C.label p s)) 0 0
    Z.fields.vacuum⟫_ℂ = _ at k
  rwa [physicalPoint_element,hv] at k

def SingleParity.centered_band (a : SingleParity F p s) (h : C.mean s = 0) :
    CenteredBand Z.translations (Z.fields.form (C.label p s)) (C.trajectory e s) where
  field := Z.centered_form _ (a.zero_entry h)
  regular := Z.shell.regular _ _
  left := (J.input e).includeBand
  right := (J.input e).includeBand
  realize x u v := by
    rw [C.trajectory_move,C.single a,show C.part p e s =
      originOp (Z.fields.form (C.label p s)) e from rfl,← Z.point_move (C.label p s) e.prop.1.le]
    exact physicalPoint_element _ _ _ _ _

#print axioms XuGap.MultipletChart.trajectory_slice
#print axioms XuGap.MultipletChart.trajectory_move
#print axioms XuGap.MultipletChart.trajectory_zero
#print axioms XuGap.MultipletChart.mean_entry
#print axioms XuGap.SingleParity.zero_entry

end XuGap
