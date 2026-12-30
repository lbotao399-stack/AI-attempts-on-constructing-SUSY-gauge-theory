import MassLift.Signs
import LatticeDag.Bounds

/-! A single coefficient target, with two different expectations. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit
open LatticeGap.Xi (Auxiliary SepA tests corrA plusRaw plusSmear plusA PlusInA)
open XuGap.ActualFiniteSU2OverlapU01
variable {tr : Trajectory} {P : Programme} {X : Auxiliary P}

/-- Same coefficient table with the zero-mass action. -/
def atZero (X : Auxiliary P) : Renormalization (massless P.tr) :=
  ⟨X.R0.ren, X.R0.ren_dim, X.R0.ren_bound⟩

def targetRaw (X : Auxiliary P) (i N : ℕ) : Raw := (X.Z i N : ℂ) • plusRaw

theorem target_mem (X : Auxiliary P) (i N : ℕ) : targetRaw X i N ∈ polyDim 6 :=
  Submodule.smul_mem _ _ plus_mem

def goal (X : Auxiliary P) (i N : ℕ) : Third :=
  labelOf _ (target_mem X i N)

theorem goal_value (X : Auxiliary P) (i N : ℕ) :
    goal X i N = (X.Z i N : ℂ) • plusName :=
  Subtype.ext (Subtype.ext (map_smul classicalZero.mkQ _ _))

theorem goal_ne (X : Auxiliary P) (i N : ℕ) : goal X i N ≠ 0 := by
  rw [goal_value]
  exact smul_ne_zero (Complex.ofReal_ne_zero.mpr (X.Z_pos i N).ne') (fun h =>
    plus_ne (congrArg Subtype.val h))

theorem smear_target (X : Auxiliary P) (i N : ℕ) (f : Test) :
    smearAt P.tr i N (targetRaw X i N) f = plusSmear X i N f := by
  funext U
  simp only [smearAt, targetRaw, plusSmear, Finset.smul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [map_smul, smul_comm (X.Z i N : ℂ), smul_comm (X.Z i N : ℂ)]

theorem targetA (X : Auxiliary P) (i N : ℕ) (f : Test) :
    centeredAt P.tr i N (targetRaw X i N) f = plusA X i N f := by
  funext U
  rw [centeredAt, smear_target]
  rfl

theorem target0 (X : Auxiliary P) (i N : ℕ) (f : Test) :
    centeredAt (massless P.tr) i N (targetRaw X i N) f =
      fun U => plusSmear X i N f U -
        algebraMap ℂ _ (expect (P.tr.β i N) 0 (plusSmear X i N f)) := by
  funext U
  change smearAt P.tr i N (targetRaw X i N) f U -
    algebraMap ℂ _ (expect (P.tr.β i N) 0 (smearAt P.tr i N (targetRaw X i N) f)) = _
  rw [smear_target]

/-- Equality in the dimension-three quotient only. -/
def SameTop (X : Auxiliary P) : Prop :=
  ∀ᶠ i in atTop, ∀ᶠ N in atTop, leading P.R i N = leading (atZero X) i N

theorem same_top_iff (X : Auxiliary P) :
    SameTop X ↔ ∀ᶠ i in atTop, ∀ᶠ N in atTop, ∀ V : Third,
      frozen.value (P.R.ren i N V.val []) = frozen.value (X.R0.ren i N V.val []) := by
  have h (i N : ℕ) : leading P.R i N = leading (atZero X) i N ↔ ∀ V : Third,
      frozen.value (P.R.ren i N V.val []) = frozen.value (X.R0.ren i N V.val []) :=
    ⟨fun e V => (label_eq (weight P.R i N V) (weight (atZero X) i N V)).1
        (LinearMap.congr_fun e V),
      fun e => LinearMap.ext fun V =>
        (label_eq (weight P.R i N V) (weight (atZero X) i N V)).2 (e V)⟩
  simp_rw [SameTop, h]

/-- A positive-order mass subtraction must lower dimension.
Only the slots of degree three are tested here. -/
theorem same_of_lower (h : ∀ᶠ i in atTop, ∀ᶠ N in atTop, ∀ V : Third,
    P.R.ren i N V.val [] - X.R0.ren i N V.val [] ∈ polyDim 5) : SameTop X := by
  rw [same_top_iff]
  filter_upwards [h] with i a
  filter_upwards [a] with N b
  intro V
  rw [sub_eq_zero.1 (low_zero le_rfl (b V))]

#print axioms MassLift.atZero
#print axioms MassLift.targetRaw
#print axioms MassLift.target_mem
#print axioms MassLift.goal
#print axioms MassLift.goal_value
#print axioms MassLift.goal_ne
#print axioms MassLift.smear_target
#print axioms MassLift.targetA
#print axioms MassLift.target0
#print axioms MassLift.SameTop
#print axioms MassLift.same_top_iff
#print axioms MassLift.same_of_lower

end MassLift
end
