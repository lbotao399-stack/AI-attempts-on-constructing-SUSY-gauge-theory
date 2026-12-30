import FdLayerClaim
import FdHeatDeriv
import FdHeatCommute
import GoT.Proof.CalculusLaws

/-!
# Strong continuity at any interior heat time
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue InsertionEstimate WordEstimate ChiralValues
open scoped NNReal
open WordShift
namespace FieldReconstruction
variable {T : Theory} {I : Type} {E : I → T.U.smooth}
variable {J : T.L →ₗ[ℂ] SchwartzMap (Fin 3 → ℝ) ℂ →ₗ[ℂ] I → I → ℂ}
variable {A : MatrixForm T} {F : OperatorField T} {V : T.L}
variable {B : T.U.BorelCalculus} {C : ℝ≥0 → I → I} {K : I → I → ℂ}
variable {τ : ℝ} {f : Test} {u i b e : I} {D : Set I}

open GoT.CalculusLaws

theorem heat_interior (B : T.U.BorelCalculus) {r : ℝ} (hr : 0 < r) (v : T.H) :
    ContinuousAt (fun t : ℝ => B.read (heat t) v) r := by
  let f (t : ℝ) (p : E4) := heat t p + (-1 : ℂ) * heat r p
  letI := B.finite v
  have b (t : ℝ) (h : 0 < t) : BddSymbol (f t) :=
    add_bdd (heat_bdd h.le) (mul_bdd (const_bdd _) (heat_bdd hr.le))
  have j : Tendsto (fun t => ∫ p, ‖f t p‖ ^ 2 ∂B.μ v) (𝓝 r) (𝓝 0) := by
    have a := tendsto_integral_filter_of_dominated_convergence
      (μ := B.μ v) (l := 𝓝 r) (F := fun t p => ‖f t p‖ ^ 2)
      (f := fun _ => (0 : ℝ)) (fun _ => (4 : ℝ))
    simp only [integral_zero] at a
    apply a
    · filter_upwards [Ioi_mem_nhds hr] with t h
      exact ((b t h).1.norm.pow_const 2).aestronglyMeasurable
    · filter_upwards [Ioi_mem_nhds hr] with t h
      refine .of_forall fun p => ?_
      have d : ‖f t p‖ ≤ 2 := by
        refine (norm_add_le _ _).trans ?_
        simp only [neg_mul,one_mul,norm_neg]
        linarith [heat_le (le_of_lt h) p,heat_le hr.le p]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [norm_nonneg (f t p)]
    · exact integrable_const _
    · refine .of_forall fun p => ?_
      have c : Continuous (fun t : ℝ => ‖f t p‖ ^ 2) := by unfold f heat;fun_prop
      simpa [f] using c.tendsto r
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have k := j.sqrt
  rw [Real.sqrt_zero] at k
  refine k.congr' ?_
  filter_upwards [Ioi_mem_nhds hr] with t h
  rw [← B.square _ (b t h),Real.sqrt_sq (norm_nonneg _)]
  unfold f
  rw [B.add _ _ (heat_bdd (le_of_lt h)) (mul_bdd (const_bdd _) (heat_bdd hr.le)),
    B.smul _ _ (heat_bdd hr.le),ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,neg_one_smul,sub_eq_add_neg]

def heated (B : T.U.BorelCalculus) (v : T.U.smooth) (r : ℝ) : T.U.smooth :=
  if h : 0 < r then warm B h v else 0

theorem heated_cont (B : T.U.BorelCalculus) (v : T.U.smooth) (k : ℕ) {r : ℝ}
    (hr : 0 < r) : ContinuousAt (fun t => (T.U.energy k (heated B v t) : T.H)) r := by
  change Tendsto (fun t => (T.U.energy k (heated B v t) : T.H)) (𝓝 r)
    (𝓝 (T.U.energy k (heated B v r) : T.H))
  rw [heated,dif_pos hr,heat_energy]
  refine (heat_interior B hr (T.U.energy k v)).tendsto.congr' ?_
  filter_upwards [Ioi_mem_nhds hr] with t ht
  rw [heated,dif_pos (show 0 < t from ht),heat_energy]
  rfl

#print axioms FieldReconstruction.heat_interior
#print axioms FieldReconstruction.heated
#print axioms FieldReconstruction.heated_cont
end FieldReconstruction
