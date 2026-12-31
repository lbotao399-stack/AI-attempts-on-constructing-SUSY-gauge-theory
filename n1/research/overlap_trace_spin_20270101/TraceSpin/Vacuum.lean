import TraceSpin.Bilinear

/-! Adjointness on the common smooth domain turns the wave equation into a vanishing vector for every complex test. -/

noncomputable section

open Filter Topology Set Function
open Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.FieldNodes LatticeDag.Symmetry
open LatticeDag.RingSplit
open scoped SchwartzMap ComplexConjugate InnerProductSpace
open MeasureTheory LatticeDag.Action LatticeDag.Charges LatticeDag.WardLabels
namespace TraceSpin

variable {T : Theory}

theorem returning (h : ThreeT T) (al : LabelAlgebraT T)
    (der : ∀ i μ V, T.δ i (T.der μ V) = T.der μ (T.δ i V))
    (co : ∀ i, ∑ μ, T.der μ (T.J μ i) = 0)
    (v : T.L) (d : ∀ k, residual T T.r k = T.δb k v) :
    top T (T.δ 1 (T.δ 0 (top T v))) = 0 := by
  have z (i j) : T.δb j (T.δ i (top T v)) = (T.a : ℂ) • T.dd i j (top T v) := by
    simpa only [btop al,map_zero,zero_add] using al.mixed i j (top T v)
  have u (i j V) : T.δ 1 (T.dd i j V) = T.dd i j (T.δ 1 V) := by
    simp only [Theory.dd,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,der]
  have x := eq_sub_of_add_eq' (al.mixed 1 1 (T.δ 0 (top T v)))
  rw [z,map_smul,u] at x
  have y := congrArg (T.δb 0) x
  rw [map_sub,map_smul,map_smul,bdd al,bdd al,z,z,map_smul,map_smul] at y
  change T.δb 0 (T.δb 1 (T.δ 1 (T.δ 0 (top T v)))) = 0
  rw [y,← smul_sub,← smul_sub,← neg_sub,smul_neg,wave h al der co v d,neg_zero,smul_zero]

def state (T : Theory) (g : Test) (V : T.L) : T.U.smooth := T.field V g T.Ω

theorem transfer (ca : ChargeActionT T) (g : Test) (i V) :
    state T g (T.δ i V) = T.Q i (state T g V) ∧
    state T g (T.δb i V) = T.Qb i (state T g V) := by
  unfold state
  constructor
  · rw [← (ca.variation i V g).1,LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,
      (ca.vacuum i).1,map_zero,sub_zero]
  · rw [← (ca.variation i V g).2,LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,
      (ca.vacuum i).2,map_zero,sub_zero]

theorem pairing (ca : ChargeActionT T) (g : Test) (w v : T.L) :
    ⟪(state T g w : T.H),(state T g (top T v) : T.H)⟫_ℂ =
    ⟪(state T g (T.δ 1 (T.δ 0 w)) : T.H),(state T g v : T.H)⟫_ℂ := by
  rw [top,Module.End.mul_apply,(transfer ca g _ _).2,(transfer ca g _ _).2,
    (transfer ca g _ _).1,(transfer ca g _ _).1,ca.star,ca.star,neg_neg]

theorem annihilates (ca : ChargeActionT T) {v : T.L}
    (z : top T (T.δ 1 (T.δ 0 (top T v))) = 0) (g : Test) :
    T.field (top T v) g T.Ω = 0 := by
  let w := T.δ 1 (T.δ 0 (top T v))
  have e : state T g (top T w) = 0 := by
    change T.field (top T (T.δ 1 (T.δ 0 (top T v)))) g T.Ω = 0
    rw [z,map_zero,LinearMap.zero_apply,LinearMap.zero_apply]
  have p := pairing ca g (top T v) w
  rw [e,Submodule.coe_zero,inner_zero_right] at p
  have u : state T g w = 0 := by
    apply Subtype.ext
    exact inner_self_eq_zero.mp p.symm
  have q := pairing ca g (top T v) v
  rw [u,Submodule.coe_zero,inner_zero_left] at q
  apply Subtype.ext
  exact inner_self_eq_zero.mp q

end TraceSpin

#print axioms TraceSpin.returning
#print axioms TraceSpin.transfer
#print axioms TraceSpin.pairing
#print axioms TraceSpin.annihilates
