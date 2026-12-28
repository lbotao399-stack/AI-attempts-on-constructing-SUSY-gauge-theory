import XuGap.SpinPush
import XuGap.ReferenceCurl

/-!
# Transport of the reference curl over the spin sphere

Both factors in the antisymmetric contraction acquire the same
undotted rotation. Its determinant is one, so no unbounded coordinate
factor enters at either pole.
-/
noncomputable section
open scoped ComplexConjugate
namespace XuGap
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
    {R : HookFrame V} {z t : WeylPair}

theorem wedge_eval (hd : frameDet z t = 1) (D : Fin 2 → Module.End ℂ V) (A : Fin 2 → V) :
    spinEval t (fun i => D i (spinEval z A)) - spinEval z (fun i => D i (spinEval t A)) =
      D 1 (A 0) - D 0 (A 1) := by
  calc
    _ = frameDet z t • (D 1 (A 0) - D 0 (A 1)) := by
      simp only [frameDet,spinEval,map_add,map_smul]
      module
    _ = _ := by rw [hd,one_smul]

theorem SpinPush.curl (g : SpinPush R z t) (hd : frameDet z t = 1) {B : V} {c : ℂ}
    (hb : R.curlAt c (spinUnit 0) (spinUnit 1) B) :
    R.curlAt c z t (g.act B) := by
  simp only [HookFrame.curlAt,HookFrame.firstRow,HookFrame.p,HookFrame.j,
    HookFrame.q,spinEval_basis] at hb
  have h := congrArg g.act hb
  rw [map_sub,g.derivative,g.derivative,g.first,g.first,g.dotted] at h
  let A := fun i => R.firstRow c z i z
  let D := fun i => R.p i z
  change spinEval (conj t) (fun i => D i (spinEval (conj z) A)) -
    spinEval (conj z) (fun i => D i (spinEval (conj t) A)) = R.q t (g.act B) at h
  rw [wedge_eval (frameDet_conj hd)] at h
  exact h

theorem frameVector_conj (z t : WeylPair) (i : Fin 2) :
    frameVector (conj z) (conj t) i = conj (frameVector z t i) := by
  fin_cases i <;> rfl

theorem spinEval_switch (a b : WeylPair) (M : Fin 2 → Fin 2 → V) :
    spinEval a (fun i => spinEval b (M i)) =
      spinEval b (fun j => spinEval a (fun i => M i j)) := by
  simp only [spinEval]
  module

variable {H τ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {G : Superalgebra D} {F : PointMultiplet G V τ}

def SpinPush.reverse (g : SpinPush F.rightHook (conj z) (conj t)) :
    SpinPush F.leftHook z t where
  act := g.act
  dotted j v := by
    have h := g.undotted j v
    rw [frameVector_conj,starRingEnd_self_apply] at h
    exact h
  undotted i v := by
    have h := g.dotted i v
    rw [frameVector_conj] at h
    exact h
  current i j := by
    have h := g.current j i
    rw [frameVector_conj,starRingEnd_self_apply,frameVector_conj] at h
    exact h.trans (spinEval_switch _ _ F.J)

theorem SpinPush.right_law (g : SpinPush F.rightHook z t) (hd : frameDet z t = 1)
    (hc : F.cX ≠ 0) : F.rightHook.curlAt F.cX z t (g.act F.Bstar) :=
  g.curl hd (F.reference_right hc)

theorem SpinPush.left_law (g : SpinPush F.rightHook (conj z) (conj t)) (hd : frameDet z t = 1)
    {L : V →ₛₗ[starRingEnd ℂ] V} (h : FieldDagger F L) (hc : F.cX ≠ 0) :
    F.leftHook.curlAt (conj F.cX) z t (g.act (L F.Bstar)) :=
  g.reverse.curl hd (h.reference_left hc)

#print axioms XuGap.wedge_eval
#print axioms XuGap.SpinPush.curl
#print axioms XuGap.frameVector_conj
#print axioms XuGap.spinEval_switch
#print axioms XuGap.SpinPush.right_law
#print axioms XuGap.SpinPush.left_law
end XuGap
