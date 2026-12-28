import XuGap.RowCurl

/-!
# Rotation of the two charges and current

Only the transformation of the two spinors and the vector current
is used. The derivative transformation follows from the mixed bracket.
-/
noncomputable section
open scoped ComplexConjugate
namespace XuGap
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
    {R : HookFrame V} {z t : WeylPair}

def frameVector (z t : WeylPair) : Fin 2 → WeylPair := ![z,t]

structure SpinPush (R : HookFrame V) (z t : WeylPair) where
  act : V →ₗ[ℂ] V
  dotted : ∀ j v, act (R.bar j v) = R.q (frameVector z t j) (act v)
  undotted : ∀ i v, act (R.Q i v) = spinEval (conj (frameVector z t i)) R.Q (act v)
  current : ∀ i j, act (R.J i j) = spinEval (conj (frameVector z t i))
    (fun k => R.j k (frameVector z t j))

theorem frameDet_conj (hd : frameDet z t = 1) : frameDet (conj z) (conj t) = 1 := by
  have h := congrArg (starRingEnd ℂ) hd
  simp only [frameDet,map_sub,map_mul,map_one] at h
  exact h

theorem HookFrame.both (R : HookFrame V) (u y : WeylPair) (v : V) :
    R.q y (spinEval u R.Q v) + spinEval u R.Q (R.q y v) =
      (2:ℂ) • spinEval u (fun i => R.p i y v) := by
  simp only [spinEval,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul]
  linear_combination (norm := module) u 0 • R.polar_bracket y 0 v + u 1 • R.polar_bracket y 1 v

variable (g : SpinPush R z t)

theorem SpinPush.derivative (i j : Fin 2) (v : V) :
    g.act (R.d i j v) = spinEval (conj (frameVector z t i))
      (fun k => R.p k (frameVector z t j) (g.act v)) := by
  apply smul_right_injective V (two_ne_zero : (2:ℂ) ≠ 0)
  dsimp only
  rw [← map_smul,← R.mixed,map_add,g.dotted,g.undotted,g.undotted,g.dotted,R.both]

theorem SpinPush.first (c : ℂ) (i : Fin 2) :
    g.act (currentCoefficient c • R.bar 0 (R.J i 0)) =
      spinEval (conj (frameVector z t i)) (fun k => R.firstRow c z k z) := by
  rw [map_smul,g.dotted,g.current]
  change currentCoefficient c • R.q z
    (spinEval (conj (frameVector z t i)) (fun k => R.j k z)) = _
  simp only [HookFrame.firstRow,spinEval,map_add,map_smul,smul_add]
  module

#print axioms XuGap.frameDet_conj
#print axioms XuGap.HookFrame.both
#print axioms XuGap.SpinPush.derivative
#print axioms XuGap.SpinPush.first
end XuGap
