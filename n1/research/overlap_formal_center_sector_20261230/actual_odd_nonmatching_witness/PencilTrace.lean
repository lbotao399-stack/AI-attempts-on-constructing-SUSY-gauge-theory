import PencilNewton

/-! The sign trace is integer valued on the source band. The Newton
step gives a continuous auxiliary path in that band, without treating the
intermediate Hermitian matrices as physical Wilson frames. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.CF
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

theorem pencil_trace_integer (A : Op I) (safe : Safe A) :
    ∃ k : ℤ, (polarity A).trace = (k:ℂ) := by
  obtain ⟨U,d,rfl⟩ := spectral_exists A safe.self
  refine ⟨∑ i, if 0 < d i then (1:ℤ) else -1,?_⟩
  rw [polarity_spectral _ _ safe,spectral,twist_formula,Matrix.trace_mul_cycle,
    U.property.1,one_mul,Matrix.trace_diagonal,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : 0 < d i <;> simp [signRoles,h]

variable {X : Type} [TopologicalSpace X] [PreconnectedSpace X]

theorem pencil_safe_family (H : X → Op I) (hc : Continuous H) (safe : ∀ x, Safe (H x))
    (x y : X) : (polarity (H x)).trace = (polarity (H y)).trace := by
  choose k hk using (fun z => pencil_trace_integer (H z) (safe z))
  have rs := (continuousOn_rsEval (n:=I) rho_lt rho_pos.le).comp_continuous hc
    (fun z => (safe z).good)
  have tr : Continuous (fun z => (polarity (H z)).trace) :=
    (((continuous_const (y:=(1/16:ℝ))).smul hc).mul rs).matrix_trace
  have cint : Continuous k := by
    apply Complex.isClosedEmbedding_intCast.isEmbedding.continuous_iff.mpr
    exact tr.congr hk
  have eq := ((IsLocallyConstant.iff_continuous _).mpr cint).apply_eq_of_preconnectedSpace x y
  rw [hk x,hk y,eq]

theorem pencil_family (H : X → Op I) (hc : Continuous H)
    (self : ∀ x, IsSelfAdjoint (H x)) (bound : ∀ x, ‖H x‖ ≤ 16)
    (gap : ∀ x, (7/60:ℝ) • (1:Op I) ≤ H x * H x)
    (x y : X) (sx : Safe (H x)) (sy : Safe (H y)) :
    (polarity (H x)).trace = (polarity (H y)).trace := by
  have data (z : X) := pencil_newton (H z) (self z) (bound z) (gap z)
  have hinv : Continuous (fun z => (H z)⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    refine (continuousAt_matrix_inv (H z) ?_).comp hc.continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (data z).1
  have step : Continuous (fun z => pencilNewton (H z)) :=
    (continuous_const (y:=(1/2:ℝ))).smul (hc.add hinv)
  have eq := pencil_safe_family _ step (fun z => (data z).2.1) x y
  rwa [(data x).2.2 sx,(data y).2.2 sy] at eq

theorem pencil_trace (A B G L : Op I) (sa : Safe A) (sb : Safe B)
    (gsa : IsSelfAdjoint G) (gs : G*G=1)
    (a : (4/5:ℝ) • (1:Op I) ≤ A*A) (b : (4/5:ℝ) • (1:Op I) ≤ B*B)
    (ra : L-1 ≤ hermPart (G*A)) (rb : L-1 ≤ hermPart (G*B))
    (δ : (A-B)*(A-B) ≤ (2:ℝ) • L) :
    (polarity A).trace = (polarity B).trace := by
  let H : unitInterval → Op I := fun t => pencilPoint A B t.val
  have cont : Continuous H := by
    unfold H pencilPoint
    fun_prop
  have p : H 0 = A := by
    change pencilPoint A B 0 = A
    simp [pencilPoint]
  have q : H 1 = B := by
    change pencilPoint A B 1 = B
    simp [pencilPoint]
  have r := pencil_family H cont (fun t => pencil_self A B sa.self sb.self t.val)
    (fun t => pencil_norm A B sa sb t.val t.property.1 t.property.2)
    (fun t => pencil_gap A B G L sa.self sb.self gsa gs a b ra rb δ t.val
      t.property.1 t.property.2) 0 1 (p.symm ▸ sa) (q.symm ▸ sb)
  rwa [p,q] at r

#print axioms pencil_trace_integer
#print axioms pencil_safe_family
#print axioms pencil_family
#print axioms pencil_trace
end Actual1655.EvenFlux
