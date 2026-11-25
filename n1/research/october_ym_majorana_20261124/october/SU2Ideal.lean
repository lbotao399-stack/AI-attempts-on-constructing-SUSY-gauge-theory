-- SPDX-License-Identifier: Apache-2.0
import SU2Dimension

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.SU2
open Matrix Function Filter NormedSpace YM YM.Next.Foundations
open scoped Topology Matrix.Norms.Frobenius BigOperators Classical ComplexOrder

private abbrev G := SUtwo
private abbrev M := Matrix (Fin 2) (Fin 2) ℂ

/- The determinant derivative and two-by-two matrix identity are reproduced
   from SU2Dimension, where their declarations are private. -/
private lemma trzero(X:M)(ht:X∈ G.lie): X 0 0+X 1 1=0:=by
    let f(t:ℝ):= NormedSpace.exp (t • X)
    have hV:HasDerivAt f X 0:=by simpa only[zero_smul,NormedSpace.exp_zero,one_mul] using! hasDerivAt_exp_smul_const X (0:ℝ)
    have hv(t:ℝ):det (f t)=1:=by
        obtain ⟨q,hp⟩:= (show G.Generates X from ht) t
        change G.mat q=f t at hp; rw[← hp]; exact q.property
    have hh(i j:Fin 2):HasDerivAt (fun t=> f t i j) (X i j) 0:=by
        let A : M →L[ℝ] ℂ:= LinearMap.toContinuousLinearMap { toFun:=fun y=> y i j, map_add':=fun _ _ => rfl, map_smul':=fun _ _=> rfl }
        exact A.hasFDerivAt.comp_hasDerivAt _ hV
    have hz:= ((hh 0 0).mul (hh 1 1)).sub ((hh 0 1).mul (hh 1 0));
    have hH: HasDerivAt (fun t=> det (f t)) _ 0 := hz.congr_of_eventuallyEq (Eventually.of_forall (fun t=> Matrix.det_fin_two ..))
    simp_rw [hv] at hH; simpa only [show f 0=(1:M) by simp [f],Matrix.one_apply, ite_true, show ¬(1:Fin 2)=0 from by decide, show ¬(0:Fin 2)=1 from by decide, ite_false, zero_mul,mul_zero,one_mul,mul_one,sub_zero, zero_add, ↓reduceIte] using hH.unique (hasDerivAt_const ..)
private theorem double_comm (X Y : M) (hx : X ∈ G.lie) (hy : Y ∈ G.lie) :
    X * (X * Y - Y * X) - (X * Y - Y * X) * X =
      (2 * (X * X).trace) • Y - (2 * (X * Y).trace) • X := by
  have hX : X 1 1 = -X 0 0 := (neg_eq_iff_add_eq_zero.mpr (trzero X hx)).symm
  have hY : Y 1 1 = -Y 0 0 := (neg_eq_iff_add_eq_zero.mpr (trzero Y hy)).symm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.diag, hX, hY] <;> ring

private theorem color_inner_trace (x y : G.Color) :
    ((4 * inner ℝ x y : ℝ) : ℂ) = -2 * (G.colorMat x * G.colorMat y).trace := by
  have h := G.trace_color x y
  change -_ = (2 : ℝ) * inner ℝ x y at h
  have hi := G.trace_color_real x y
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, hi]
  linarith

private theorem double_ad (x : G.Color) :
    G.ad x ∘ₗ G.ad x =
      (4 : ℝ) • ((innerSL ℝ x).toLinearMap.smulRight x)
        - (4 * inner ℝ x x) • LinearMap.id := by
  ext y : 1
  apply G.colorMat_injective
  change G.colorMat (G.ad x (G.ad x y)) =
    G.colorMat ((4 : ℝ) • (inner ℝ x y • x) - (4 * inner ℝ x x) • y)
  simp only [G.colorMat_ad]
  refine (double_comm (G.colorMat x) (G.colorMat y) (G.colorMat_mem x) (G.colorMat_mem y)).trans ?_
  simp only [map_sub, map_smul, ← mul_smul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, color_inner_trace]
  change (2 * (G.colorMat x * G.colorMat x).trace) * G.colorMat y i j -
      (2 * (G.colorMat x * G.colorMat y).trace) * G.colorMat x i j = _
  ring

/-- In the defining representation the double commutator is minus four times
    the squared length of the generator times the perpendicular component. -/
theorem matrix_double_commutator (x y : G.Color) :
    G.colorMat x * (G.colorMat x * G.colorMat y - G.colorMat y * G.colorMat x) -
      (G.colorMat x * G.colorMat y - G.colorMat y * G.colorMat x) * G.colorMat x =
    (4 * inner ℝ x y) • G.colorMat x - (4 * inner ℝ x x) • G.colorMat y := by
  have h := congrArg (fun L : G.Color →ₗ[ℝ] G.Color => G.colorMat (L y)) (double_ad x)
  simpa only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
    LinearMap.id_apply, map_sub, map_smul, smul_smul, G.colorMat_ad] using h

/-- Every nonzero element of an invariant real matrix subspace of the
    defining Lie algebra forces that subspace to contain the entire algebra. -/
theorem ideal_of_nonzero (I : Submodule ℝ G.Mat) (inside : I ≤ G.lie)
    (closed : ∀ X ∈ G.lie, ∀ Y ∈ I, X * Y - Y * X ∈ I)
    {X : G.Mat} (mem : X ∈ I) (hne : X ≠ 0) : I = G.lie := by
  let x := G.projectColor X
  have repX : G.colorMat x = X := G.colorMat_project_self (inside mem)
  have nx : x ≠ 0 := by
    intro zero
    exact hne (by rw [← repX, zero, map_zero])
  have scale : 4 * inner ℝ x x ≠ 0 := (mul_pos (by norm_num) (real_inner_self_pos.mpr nx)).ne'
  apply le_antisymm inside
  intro Y hY
  let y := G.projectColor Y
  have repY : G.colorMat y = Y := G.colorMat_project_self hY
  have xy : X * Y - Y * X ∈ I := by
    simpa only [neg_sub] using I.neg_mem (closed Y hY X mem)
  have twice := closed X (inside mem) _ xy
  have value := matrix_double_commutator x y
  rw [repX, repY] at value
  rw [value] at twice
  have scaled : (4 * inner ℝ x x) • Y ∈ I := by
    simpa only [sub_sub_cancel] using I.sub_mem (I.smul_mem (4 * inner ℝ x y) mem) twice
  simpa only [smul_smul, inv_mul_cancel₀ scale, one_smul] using I.smul_mem (4 * inner ℝ x x)⁻¹ scaled

/-- The nonabelian clause follows from Casimir eight, and the ideal clause
    follows by double commutation with a single nonzero ideal element. -/
theorem defining_lie_simple : SUtwo.Simple := by
  constructor
  · by_contra! commute
    have vanishes (x : G.Color) : G.ad x = 0 := by
      ext y : 1
      apply G.colorMat_injective
      simpa only [LinearMap.zero_apply, map_zero, G.colorMat_ad] using
        commute (G.colorMat x) (G.colorMat_mem x) (G.colorMat y) (G.colorMat_mem y)
    have known := YM.OctoberReview.su2_casimir
    norm_num [Gauge.casimir, vanishes] at known
  · intro I inside closed
    by_cases zero : I = ⊥
    · exact Or.inl zero
    obtain ⟨X, mem, hne⟩ := (Submodule.ne_bot_iff ..).mp zero
    exact Or.inr (ideal_of_nonzero I inside closed mem hne)

end OctoberRecovery.SU2

open Lean in
run_cmd do
  let env ← getEnv
  for name in [`YM.Examples.SU2.simple, `YangMills.su2Simple] do
    if env.contains name then throwError "Upstream simplicity declaration available: {name}"

#print axioms OctoberRecovery.SU2.matrix_double_commutator
#print axioms OctoberRecovery.SU2.ideal_of_nonzero
#print axioms OctoberRecovery.SU2.defining_lie_simple
