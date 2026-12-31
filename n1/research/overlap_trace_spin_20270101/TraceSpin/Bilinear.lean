import TraceSpin.Conserved

/-! Two dotted variations turn the conserved response into the wave equation. The coefficient of the mixed algebra is never inverted. -/

noncomputable section

open Filter Topology Set Function
open Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.FieldNodes LatticeDag.Symmetry
open LatticeDag.RingSplit
open scoped SchwartzMap ComplexConjugate InnerProductSpace
open MeasureTheory LatticeDag.Action LatticeDag.Charges LatticeDag.WardLabels
namespace TraceSpin

variable {T : Theory}

def top (T : Theory) : Module.End ℂ T.L := T.δb 0 * T.δb 1

theorem bzero (al : LabelAlgebraT T) (i V) : T.δb i (T.δb i V) = 0 := by
  have h := al.antib i i V
  rw [← two_smul ℂ] at h
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

theorem btop (al : LabelAlgebraT T) (i V) : T.δb i (top T V) = 0 := by
  change T.δb i (T.δb 0 (T.δb 1 V)) = 0
  fin_cases i
  · exact bzero al _ _
  · simpa only [bzero al,map_zero,add_zero] using al.antib 1 0 (T.δb 1 V)

theorem topb (al : LabelAlgebraT T) (i V) : top T (T.δb i V) = 0 := by
  change T.δb 0 (T.δb 1 (T.δb i V)) = 0
  fin_cases i
  · have e := congrArg (T.δb 0) (al.antib 1 0 V)
    simpa only [map_add,bzero al,add_zero,map_zero] using e
  · change T.δb 0 (T.δb 1 (T.δb 1 V)) = 0
    rw [bzero al,map_zero]

theorem bdd (al : LabelAlgebraT T) (b i j V) :
    T.δb b (T.dd i j V) = T.dd i j (T.δb b V) := by
  simp only [Theory.dd,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,al.δb_der]

theorem topdd (al : LabelAlgebraT T) (i j V) :
    top T (T.dd i j V) = T.dd i j (top T V) := by
  simp only [top,Module.End.mul_apply,bdd al]

theorem commute (al : LabelAlgebraT T) (i j k l V) :
    T.dd i j (T.dd k l V) = T.dd k l (T.dd i j V) := by
  simp only [Theory.dd,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by
    rw [smul_comm,al.der_der]

theorem collapse (al : LabelAlgebraT T) (i k v) :
    top T (T.δ i (T.δb k v)) = (T.a : ℂ) • T.dd i k (top T v) := by
  have r := congrArg (top T) (al.mixed i k v)
  rwa [map_add,topb al,add_zero,map_smul,topdd al] at r

theorem wave (h : ThreeT T) (al : LabelAlgebraT T)
    (der : ∀ i μ V, T.δ i (T.der μ V) = T.der μ (T.δ i V))
    (co : ∀ i, ∑ μ, T.der μ (T.J μ i) = 0)
    (v : T.L) (d : ∀ k, residual T T.r k = T.δb k v) :
    (T.a : ℂ) • (T.dd 0 1 (T.dd 1 0 (top T v)) - T.dd 1 1 (T.dd 0 0 (top T v))) = 0 := by
  have e := congrArg (top T) (divergence h al der co)
  simp only [map_add,map_sub,map_zero,d,topdd al,collapse al,map_smul] at e
  rw [commute al 1 0,commute al 0 0] at e
  linear_combination (norm := module) (1/2 : ℂ) • e

end TraceSpin

#print axioms TraceSpin.bzero
#print axioms TraceSpin.btop
#print axioms TraceSpin.topb
#print axioms TraceSpin.bdd
#print axioms TraceSpin.topdd
#print axioms TraceSpin.commute
#print axioms TraceSpin.collapse
#print axioms TraceSpin.wave
