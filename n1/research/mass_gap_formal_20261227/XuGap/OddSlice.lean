import XuGap.LocalCore
import XuGap.ApartRegions
import XuGap.OddBoost
import XuGap.BoostColumnLimit
import XuGap.RealCutoff

/-!
# The short odd smears at a physical scale

Local approximation is a property of the two exact time columns.
The inputs need only be approximated on one and the same vector.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : JointSpectrum H) {Ω : H}


def columnBump : ContDiffBump (0:ℝ) := ⟨1/16,1/8,by norm_num,by norm_num⟩

def columnBall (e : GapScale) (r : ℝ) (y : Spatial) : Set Momentum :=
  Metric.closedBall ((e:ℝ)⁻¹ • spaceVector y) ((e:ℝ)⁻¹*r)

theorem columnBall_apart (e : GapScale) (r : ℝ) {x y : Spatial}
    (h : 6*r < ‖y-x‖) : apart (columnBall e r x) (columnBall e r y) := by
  apply equal_time_balls
  · rfl
  rw [← smul_sub,← map_sub,norm_smul,spaceVector_norm,
    Real.norm_of_nonneg (inv_pos.mpr e.property.1).le,norm_sub_rev]
  linarith [mul_lt_mul_of_pos_left h (inv_pos.mpr e.property.1)]

variable (e : GapScale) {D : ℝ → H →L[ℂ] H} {m : ℕ} {C : ℝ}
    (hg : S.cut 0 Ω = Ω) (h : SliceGrowth D m C)


def adjointSlice (D : ℝ → H →L[ℂ] H) (b : ℝ) := ContinuousLinearMap.adjoint (D b)

theorem SliceGrowth.star (h : SliceGrowth D m C) : SliceGrowth (adjointSlice D) m C where
  nonneg := h.nonneg
  poly j := by rw [adjointSlice,ContinuousLinearMap.adjoint.norm_map]; exact h.poly j

def SliceLocalized {ι : Type*} (F : ContinuumFields S.resolution ι) (r : ℝ)
    (p : Bool) (f : TimeTest) :=
  ∀ y v, LocalVector F (columnBall e r y) p ((S.input e).includeBand v)
    (S.timeColumn e hg h f y v) (S.timeColumn e hg h.star f y v)

def shortColumnCost (C : ℝ) (m : ℕ) := 2*liftCost C m (timeBump columnBump)

def columnOdd (C : ℝ) (m : ℕ) (r : ℝ) :=
  2 * oddConstant (6*r) (shortColumnCost C m) (shortColumnCost C m) spatialKernel

variable {ι : Type*} {F : ContinuumFields S.resolution ι} {r : ℝ}

def JointSpectrum.oddSlice
    (hl : SliceLocalized S e hg h F r true (timeBump columnBump)) :
    OddBand H (6*r) (shortColumnCost C m) (shortColumnCost C m) where
  A := S.timeColumn e hg h (timeBump columnBump)
  B := S.timeColumn e hg h.star (timeBump columnBump)
  contA _ := (S.timeColumn_cont e hg h _).clm_apply continuous_const
  contB _ := (S.timeColumn_cont e hg h.star _).clm_apply continuous_const
  boundA := S.timeColumn_norm e hg h _
  boundB := S.timeColumn_norm e hg h.star _
  locality x y hd v := (hl x v).anti (hl y v) (columnBall_apart e r hd)

def JointSpectrum.oddFrame
    (hl : SliceLocalized S e hg h F r true (timeBump columnBump)) :
    OddFrame H (columnOdd C m r) where
  D y := S.spatialSlice e D y 0
  cont := S.spatialSlice_cont e D 0
  bound := C * (1+((0:ℕ):ℝ))^m
  bounded y := (h.at_position S e y).poly 0
  radius := 6*r
  M := shortColumnCost C m
  N := shortColumnCost C m
  smear := S.oddSlice e hg h hl
  P := S.cut e
  contract := (S.cut_band e).contraction
  u := (S.boostCuts hg e).forward
  v := (S.boostCuts hg e).backward
  f := columnBump
  short := by norm_num [columnBump]
  cov := S.timeColumn_unit e hg h columnBump
  constant := le_rfl

#print axioms XuGap.columnBall_apart
#print axioms XuGap.SliceGrowth.star

end XuGap
