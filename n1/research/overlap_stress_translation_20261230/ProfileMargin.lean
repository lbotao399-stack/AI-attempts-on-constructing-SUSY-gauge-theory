import SpatialDistance
import SpatialDer

/-!
# Only the spatial boundary can contribute to a spatial derivative
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory Filter
namespace LocalStress
variable {T : Theory}

theorem space_nonneg (x : E4) : 0 ≤ spaceSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem space_continuous : Continuous spaceSq := by
  unfold spaceSq
  fun_prop

theorem slab {τ r : ℝ} {f : Test} (uf : ChargeProfile τ r f)
    {j : Fin 4} (hj : j ≠ 0) :
    tsupport (spatialDer j f) ⊆ {x : E4 | |x 0| ≤ τ ∧ r^2 ≤ spaceSq x} := by
  obtain ⟨_,η,χ,ef,sl,_,ball⟩ := uf
  have z (x : E4) (t : ℝ) : (x + t • EuclideanSpace.single j (1:ℝ)) 0 = x 0 := by
    simp [EuclideanSpace.single_apply,hj,hj.symm]
  have h : IsClosed {x : E4 | |x 0| ≤ τ ∧ r^2 ≤ spaceSq x} :=
    (isClosed_le (by fun_prop : Continuous (fun x : E4 => |x 0|)) continuous_const).inter
      (isClosed_le continuous_const space_continuous)
  refine closure_minimal ?_ h
  intro x hx
  change spatialDer j f x ≠ 0 at hx
  constructor
  · by_contra hn
    have u : η (x 0) = 0 := by
      by_contra nz
      exact hn (abs_le.mpr (sl (subset_closure (show x 0 ∈ Function.support η from nz))))
    apply hx
    apply flat_line
    exact Filter.Eventually.of_forall fun t => by rw [ef, ef x, z, u]; simp
  · by_contra! hn
    apply hx
    apply flat_line
    have c : Continuous (fun t : ℝ => spaceSq (x + t • EuclideanSpace.single j 1)) :=
      space_continuous.comp (by fun_prop : Continuous (fun t : ℝ =>
        x + t • EuclideanSpace.single j (1:ℝ)))
    have a := c.continuousAt (x := 0) (gt_mem_nhds (show _ < r^2 by simpa using hn))
    filter_upwards [a] with t ht
    rw [ef, ef x, z, ball _ (le_of_lt ht), ball _ hn.le]

theorem derivative_separated {τ r ρ : ℝ} {f h : Test}
    (uf : ChargeProfile τ r f) (d : InDiamond ρ h) (m : 2 * ρ + τ < r)
    {j : Fin 4} (hj : j ≠ 0) : Spacelike (spatialDer j f) h := by
  intro x hx y hy
  obtain ⟨a,b⟩ := slab uf hj hx
  apply margin m (d y hy) a
  exact (le_abs_self r).trans ((Real.sqrt_sq_eq_abs r).symm.le.trans (Real.sqrt_le_sqrt b))

#print axioms LocalStress.space_nonneg
#print axioms LocalStress.space_continuous
#print axioms LocalStress.slab
#print axioms LocalStress.derivative_separated
end LocalStress
