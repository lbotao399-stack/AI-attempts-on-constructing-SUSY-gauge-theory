import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-!
# An invariant exhaustion by orthogonal projections

If each projection has range in the initial domain and the symmetric
operator preserves that range, projection commutes with the adjoint on
its domain. Strong convergence to the identity gives the actual graph
core, and the adjoint is self-adjoint. No bound uniform in the
projection index is needed.
-/

noncomputable section
open Filter
open scoped InnerProductSpace LinearPMap Topology

namespace SectorGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- Essential self-adjointness with an explicit graph approximation. -/
def Essential (R : H →ₗ.[ℂ] H) : Prop :=
  Dense (R.domain : Set H) ∧ R ≤ R† ∧ IsSelfAdjoint R† ∧
    ∀ x : R†.domain, ∃ v : ℕ → R.domain,
      Tendsto (fun n => (v n : H)) atTop (𝓝 (x : H)) ∧
      Tendsto (fun n => R (v n)) atTop (𝓝 (R† x))

namespace Essential

variable {R : H →ₗ.[ℂ] H}

/-- Adjoints reverse extensions of densely defined operators. -/
theorem reverse {S : H →ₗ.[ℂ] H} (dense : Dense (R.domain : Set H))
    (inc : R ≤ S) : S† ≤ R† := by
  have ds : Dense (S.domain : Set H) := dense.mono inc.1
  apply LinearPMap.IsFormalAdjoint.le_adjoint dense
  intro v w
  rw [LinearPMap.apply_comp_inclusion inc v]
  exact (LinearPMap.adjoint_isFormalAdjoint ds).symm _ _

/-- In particular there is no choice of self-adjoint boundary condition. -/
theorem unique (a : Essential R) {S : H →ₗ.[ℂ] H}
    (inc : R ≤ S) (sa : IsSelfAdjoint S) : S = R† := by
  have le := reverse a.1 inc
  rw [LinearPMap.isSelfAdjoint_def.mp sa] at le
  have ge := reverse sa.dense_domain le
  rw [LinearPMap.isSelfAdjoint_def.mp a.2.2.1,
    LinearPMap.isSelfAdjoint_def.mp sa] at ge
  exact le_antisymm le ge

/-- Each invariant band is also a reducing band for the adjoint. -/
theorem project (dense : Dense (R.domain : Set H)) (sym : R.IsFormalAdjoint R)
    (J : H →L[ℂ] H) (herm : ∀ x y, ⟪J x, y⟫_ℂ = ⟪x, J y⟫_ℂ)
    (idem : ∀ x, J (J x) = J x) (mem : ∀ x, J x ∈ R.domain)
    (pres : ∀ v : R.domain, J v = v → J (R v) = R v)
    (x : R†.domain) :
    R ⟨J x, mem x⟩ = J (R† x) := by
  let p (v : H) : R.domain := ⟨J v, mem v⟩
  have k (v : H) : J (R (p v)) = R (p v) := pres _ (idem v)
  apply ext_inner_right ℂ
  intro z
  calc
    ⟪R (p x), z⟫_ℂ = ⟪R (p x), J z⟫_ℂ := by rw [← herm, k]
    _ = ⟪J x, R (p z)⟫_ℂ := sym (p x) (p z)
    _ = ⟪(x : H), R (p z)⟫_ℂ := by rw [herm, k]
    _ = ⟪R† x, J z⟫_ℂ := (LinearPMap.adjoint_isFormalAdjoint dense x (p z)).symm
    _ = ⟪J (R† x), z⟫_ℂ := (herm _ _).symm

theorem of_exhaustion (sym : R.IsFormalAdjoint R)
    (J : ℕ → H →L[ℂ] H)
    (herm : ∀ n x y, ⟪J n x, y⟫_ℂ = ⟪x, J n y⟫_ℂ)
    (idem : ∀ n x, J n (J n x) = J n x)
    (mem : ∀ n x, J n x ∈ R.domain)
    (pres : ∀ n (v : R.domain), J n v = v → J n (R v) = R v)
    (lim : ∀ x, Tendsto (fun n => J n x) atTop (𝓝 x)) : Essential R := by
  have dense : Dense (R.domain : Set H) := fun x =>
    mem_closure_of_tendsto (lim x) (Eventually.of_forall fun n => mem n x)
  have inc : R ≤ R† := LinearPMap.IsFormalAdjoint.le_adjoint dense sym
  have core (x : R†.domain) : ∃ v : ℕ → R.domain,
      Tendsto (fun n => (v n : H)) atTop (𝓝 (x : H)) ∧
      Tendsto (fun n => R (v n)) atTop (𝓝 (R† x)) := by
    refine ⟨fun n => ⟨J n x, mem n x⟩, lim x, ?_⟩
    exact (lim (R† x)).congr' (Eventually.of_forall fun n =>
      (project dense sym (J n) (herm n) (idem n) (mem n) (pres n) x).symm)
  refine ⟨dense, inc, LinearPMap.isSelfAdjoint_def.mpr
    (le_antisymm (reverse dense inc) ?_), core⟩
  have ds : Dense (R†.domain : Set H) := dense.mono inc.1
  apply LinearPMap.IsFormalAdjoint.le_adjoint ds
  intro x y
  obtain ⟨v, hv, hw⟩ := core y
  have e (n : ℕ) : ⟪R† x, (v n : H)⟫_ℂ = ⟪(x : H), R (v n)⟫_ℂ :=
    LinearPMap.adjoint_isFormalAdjoint dense x (v n)
  exact tendsto_nhds_unique
    ((tendsto_const_nhds (x := R† x)).inner hv)
    (((tendsto_const_nhds (x := (x : H))).inner hw).congr'
      (Eventually.of_forall fun n => (e n).symm))


/-- A bounded sequence of graph values over a sequence converging to x
puts x in the adjoint domain. No weak compactness assumption is used. -/
theorem domain_of_bound (sym : R.IsFormalAdjoint R) {x : H}
    (v : ℕ → R.domain) (lim : Tendsto (fun n => (v n : H)) atTop (𝓝 x))
    (B : ℝ) (bound : ∀ n, ‖R (v n)‖ ≤ B) : x ∈ R†.domain := by
  apply (R.mem_adjoint_domain_iff x).mpr
  refine AddMonoidHomClass.continuous_of_bound _ B (fun w => ?_)
  change ‖⟪x,R w⟫_ℂ‖ ≤ B * ‖(w : H)‖
  have a : Tendsto (fun n => ‖⟪(v n : H),R w⟫_ℂ‖) atTop (𝓝 ‖⟪x,R w⟫_ℂ‖) :=
    (lim.inner tendsto_const_nhds).norm
  refine le_of_tendsto a (Eventually.of_forall fun n => ?_)
  rw [← sym]
  exact (norm_inner_le_norm (𝕜 := ℂ) _ _).trans
    (mul_le_mul_of_nonneg_right (bound n) (norm_nonneg _))

end Essential
end SectorGap

#print axioms SectorGap.Essential.unique
#print axioms SectorGap.Essential.project
#print axioms SectorGap.Essential.of_exhaustion
#print axioms SectorGap.Essential.domain_of_bound
