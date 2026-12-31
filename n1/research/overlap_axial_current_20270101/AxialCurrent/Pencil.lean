import AxialCurrent.Spin

/-! Test all complex spinors against their conjugates on the common smooth domain. -/

noncomputable section

open Filter Topology Set Function
open Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.FieldNodes LatticeDag.Symmetry LatticeDag.Split
open LatticeDag.NameList LatticeDag.RingSplit Recon.Quarter
open LatticeDag.RingSplit.FreeModel (freeM)
open scoped SchwartzMap ComplexConjugate InnerProductSpace
open MeasureTheory LatticeDag.Action LatticeDag.Charges LatticeDag.WardLabels
open LatticeDag.Flow
open LatticeDag.Xi LatticeDag.Decay
open TraceSpin
namespace AxialCurrent

variable {T : Theory}

def q (T : Theory) (x y : ℂ) : Module.End ℂ T.L := x • T.δ 0 + y • T.δ 1
def b (T : Theory) (x y : ℂ) : Module.End ℂ T.L := conj x • T.δb 0 + conj y • T.δb 1

theorem q_zero (al : LabelAlgebraT T) (i V) : T.δ i (T.δ i V) = 0 := by
  have h := al.anti i i V
  rw [← two_smul ℂ] at h
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

theorem nil (al : LabelAlgebraT T) (x y : ℂ) (V) : q T x y (q T x y V) = 0 := by
  simp only [q,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,q_zero al]
  linear_combination (norm := module) (x*y) • al.anti 0 1 V

theorem adjoint (ca : ChargeActionT T) (x y : ℂ) (g : Test) (W V : T.L) :
    ⟪(state T g W : T.H),(state T g (b T x y V) : T.H)⟫_ℂ =
      -⟪(state T g (q T x y W) : T.H),(state T g V : T.H)⟫_ℂ := by
  have t (a d : ℂ) (X Y : T.L) :
      state T g (a • X + d • Y) = a • state T g X + d • state T g Y := by simp [state]
  simp only [b,q,LinearMap.add_apply,LinearMap.smul_apply,t,(transfer ca g _ _).1,
    (transfer ca g _ _).2,Submodule.coe_add,Submodule.coe_smul,inner_add_right,inner_add_left,
    inner_smul_right,inner_smul_left,ca.star]
  ring

theorem annihilate (ca : ChargeActionT T) (x y : ℂ) (g : Test) (V : T.L)
    (z : q T x y (b T x y V) = 0) : state T g (b T x y V) = 0 := by
  have p := adjoint ca x y g (b T x y V) V
  rw [z,show state T g 0 = 0 by simp [state],Submodule.coe_zero,inner_zero_left,neg_zero] at p
  exact Subtype.ext (inner_self_eq_zero.mp p)

theorem b_column (al : LabelAlgebraT T) (h : TwoT T) (m : MirrorLaw T)
    (k l : Fin 2) (x y : ℂ) :
    T.δb l (part T k x y) = -q T x y
      (x • (T.δb l (T.bi T.R 0 k) + jb T 0 k l) + y • (T.δb l (T.bi T.R 1 k) + jb T 1 k l)) := by
  simp only [part,map_add,map_smul,b_answer al h m,show eps 0 0 = 0 by simp [eps],
    show eps 0 1 = 1 by simp [eps],show eps 1 0 = -1 by simp [eps],show eps 1 1 = 0 by simp [eps],
    q,LinearMap.add_apply,LinearMap.smul_apply]
  module

theorem diagonal (ca : ChargeActionT T) (al : LabelAlgebraT T) (h : TwoT T) (m : MirrorLaw T)
    (k : Fin 2) (g : Test) (x y : ℂ) : state T g (b T x y (part T k x y)) = 0 := by
  apply annihilate ca
  simp only [b,LinearMap.add_apply,LinearMap.smul_apply,b_column al h m,map_smul,map_add,
    map_neg,nil al,neg_zero,smul_zero,zero_add]

end AxialCurrent

#print axioms AxialCurrent.q_zero
#print axioms AxialCurrent.nil
#print axioms AxialCurrent.adjoint
#print axioms AxialCurrent.annihilate
#print axioms AxialCurrent.b_column
#print axioms AxialCurrent.diagonal
