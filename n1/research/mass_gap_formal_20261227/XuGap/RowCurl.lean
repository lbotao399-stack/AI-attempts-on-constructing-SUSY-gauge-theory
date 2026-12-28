import XuGap.SpinBasis

/-!
# The only special curl in the two-site displacement

The current is retained on a rank-one ray. The displacement row may
be arbitrary. In the complementary row the mixed bracket gives the
primitive explicitly. The parallel row uses a single scalar curl law.
-/
noncomputable section
namespace XuGap
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
    {R : HookFrame V} {s : V} {c : ℂ} {z t : WeylPair}

def HookFrame.crossRow (R : HookFrame V) (c : ℂ) (z : WeylPair)
    (i k : Fin 2) : V :=
  (1/2:ℂ) • R.Q i (R.firstRow c z k z) - currentCoefficient c • R.p k z (R.j i z)

def HookFrame.curlAt (R : HookFrame V) (c : ℂ) (z t : WeylPair) (B : V) : Prop :=
  R.p 1 z (R.firstRow c z 0 z) - R.p 0 z (R.firstRow c z 1 z) = R.q t B

def diagonalRow (B : V) (i k : Fin 2) : V :=
  if i = k then 0 else if i = 1 then B else -B

theorem HookFrame.curlAt.row {B : V} (a : R.curlAt c z t B) (i k : Fin 2) :
    R.p i z (R.firstRow c z k z) - R.p k z (R.firstRow c z i z) =
      R.q t (diagonalRow B i k) := by
  unfold HookFrame.curlAt at a
  fin_cases i <;> fin_cases k <;> simp [diagonalRow,a]
  rw [← a,neg_sub]

theorem HookFrame.curlCommuteP (R : HookFrame V) (i k : Fin 2) (r : WeylPair) (v : V) :
    R.Q i (R.p k r v) = R.p k r (R.Q i v) := by
  simp only [HookFrame.p,spinEval,LinearMap.add_apply,LinearMap.smul_apply,
    map_add,map_smul,R.commute]

variable (a : CurrentScalar R s c)
include a

theorem CurrentScalar.q_p (k : Fin 2) (u r : WeylPair) (v : V) :
    R.q u (R.p k r v) = R.p k r (R.q u v) := by
  simp only [HookFrame.p,HookFrame.q,spinEval,LinearMap.add_apply,LinearMap.smul_apply,
    map_add,map_smul,a.commute]
  module

theorem CurrentScalar.cross (hd : frameDet z t = 1) (i k : Fin 2) :
    R.p i t (R.firstRow c z k z) - R.p k z (R.firstRow c z i t) =
      R.q t (R.crossRow c z i k) := by
  have m := R.polar_bracket t i (R.firstRow c z k z)
  rw [a.first hd,R.curlCommuteP] at m
  rw [a.complement hd,HookFrame.crossRow,map_sub,map_smul,map_smul,a.q_p,
    map_add,map_smul,map_smul]
  linear_combination (norm := module) (-1/2:ℂ) • m

#print axioms XuGap.HookFrame.curlAt.row
#print axioms XuGap.HookFrame.curlCommuteP
#print axioms XuGap.CurrentScalar.q_p
#print axioms XuGap.CurrentScalar.cross
end XuGap
