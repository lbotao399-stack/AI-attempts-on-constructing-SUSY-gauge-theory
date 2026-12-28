import XuGap.MovingGraph
import XuGap.MovingDerivative

/-!
# Strong generators on the common domain

The ordinary derivative at the origin determines the action on
every parallel line by the group law. Testing the resulting two
derivatives also identifies operators which commute with momentum.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)

def axis (j : Fin 4) : Momentum := jointVector (coordinateAxis j)

theorem axis_split (t : ℝ) (j : Fin 4) : splitPosition (t • axis j) = t • coordinateAxis j := rfl

theorem time_axis_norm : ‖axis 0‖ = 1 := by
  have h : axis 0 = EuclideanSpace.single (0 : Fin 4) (1 : ℝ) := by
    ext i
    cases i using Fin.cases with
    | zero =>
      change (1 : ℝ) = _
      simp [EuclideanSpace.single_apply]
    | succ i =>
      change (0 : ℝ) = _
      simp [EuclideanSpace.single_apply]
  rw [h,EuclideanSpace.norm_single,norm_one]

theorem ContinuumSector.axis_origin (j : Fin 4) (v : S.resolution.smooth) :
    HasDerivAt (fun t : ℝ => S.move (t • axis j) v)
      (Complex.I • (X.fields.susy.P j v : H)) 0 := X.momentum j v

theorem ContinuumSector.move_slope (j : Fin 4) (v : S.resolution.smooth) (t : ℝ) :
    HasDerivAt (fun s : ℝ => S.move (s • axis j) v)
      (Complex.I • S.move (t • axis j) (X.fields.susy.P j v)) t := by
  have h := ((S.move (t • axis j)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    (X.axis_origin j v)
  simp only [ContinuousLinearMap.coe_restrictScalars',map_smul] at h
  have h' := HasDerivAt.comp_sub_const t t (by rw [sub_self]; exact h :
    HasDerivAt (fun a : ℝ => S.move (t • axis j) (S.move (a • axis j) v))
      (Complex.I • S.move (t • axis j) (X.fields.susy.P j v)) (t-t))
  refine h'.congr_of_eventuallyEq (Eventually.of_forall fun a => ?_)
  change S.move (a • axis j) v = S.move (t • axis j) (S.move ((a-t) • axis j) v)
  rw [← ContinuousLinearMap.mul_apply,← S.move_add,← add_smul,show t+(a-t) = a by ring]

theorem ContinuumSector.generator_map (j : Fin 4) (A : H →L[ℂ] H)
    (u v : S.resolution.smooth) (ha : (v : H) = A u)
    (hc : ∀ t : ℝ, Commute A (S.move (t • axis j))) :
    (X.fields.susy.P j v : H) = A (X.fields.susy.P j u) := by
  have h := (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (X.axis_origin j u)
  have hh : HasDerivAt (fun t : ℝ => S.move (t • axis j) v)
      (A (Complex.I • (X.fields.susy.P j u : H))) 0 := by
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    rw [ha]
    exact congrArg (fun B : H →L[ℂ] H => B u) (hc t).eq.symm
  rw [map_smul] at hh
  exact smul_right_injective H Complex.I_ne_zero ((X.axis_origin j v).unique hh)

theorem ContinuumSector.momentum_shift (j : Fin 4) (x : Momentum)
    (u : S.resolution.smooth) :
    X.fields.susy.P j (S.translate x u) = S.translate x (X.fields.susy.P j u) := by
  apply Subtype.ext
  apply X.generator_map j (S.move x) _ _ rfl
  intro t
  show S.move x * _ = _ * S.move x
  rw [← S.move_add,← S.move_add,add_comm]

theorem ContinuumSector.wardCore : WardCore X.fields.susy X.fields.grade := by
  refine ⟨S.resolution.tower _ X.energy S.intervals,?_,X.fields.oddQ,X.fields.oddBar⟩
  have hc : Commute (X.fields.susy.P 0) X.fields.grade.core := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact X.generator_map 0 X.fields.grade.sign v (X.fields.grade.core v) rfl
      (fun t => X.grading _)
  exact (Commute.one_left _).add_left hc

#print axioms XuGap.axis_split
#print axioms XuGap.time_axis_norm
#print axioms XuGap.ContinuumSector.axis_origin
#print axioms XuGap.ContinuumSector.move_slope
#print axioms XuGap.ContinuumSector.generator_map
#print axioms XuGap.ContinuumSector.momentum_shift
#print axioms XuGap.ContinuumSector.wardCore

end XuGap
