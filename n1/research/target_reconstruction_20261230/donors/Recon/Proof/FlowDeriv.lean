import Recon.Stmt.Poincare

/-! # Derivatives of one-parameter groups: the product rule, and uniqueness -/

noncomputable section

open scoped InnerProductSpace Topology

open Filter

namespace Recon.FD

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem zero (F : Flow H) (v : H) : F.u 0 v = v := (F.u 0).injective (by rw [← F.add, add_zero])

theorem neg_u (F : Flow H) (t : ℝ) (v : H) : F.u (-t) (F.u t v) = v := by rw [← F.add, neg_add_cancel, zero]

theorem u_neg (F : Flow H) (t : ℝ) (v : H) : F.u t (F.u (-t) v) = v := by rw [← F.add, add_neg_cancel, zero]

/-- A fixed isometry goes through the derivative. -/
theorem iso (f : H ≃ₗᵢ[ℂ] H) {g : ℝ → H} {g' : H} {x : ℝ} (h : HasDerivAt g g' x) : HasDerivAt (fun t => f (g t)) (f g') x :=
  (((f.toContinuousLinearEquiv : H →L[ℂ] H).restrictScalars ℝ).hasFDerivAt (x := g x)).comp_hasDerivAt x h

/-- Isometries that converge strongly, applied to a convergent family. -/
theorem tends {X : Type} {l : Filter X} {U : X → H ≃ₗᵢ[ℂ] H} {V : H ≃ₗᵢ[ℂ] H} {w : X → H} {v : H} (hU : Tendsto (fun x => U x v) l (𝓝 (V v)))
    (hw : Tendsto w l (𝓝 v)) : Tendsto (fun x => U x (w x)) l (𝓝 (V v)) := by
  refine tendsto_iff_dist_tendsto_zero.mpr ?_
  have a := tendsto_iff_dist_tendsto_zero.mp hw
  have b := tendsto_iff_dist_tendsto_zero.mp hU
  refine squeeze_zero (fun _ => dist_nonneg) (fun x => ?_) (by simpa using a.add b)
  refine (dist_triangle _ (U x v) _).trans (add_le_add (le_of_eq ?_) le_rfl)
  exact (U x).dist_map _ _

/-- The product rule for a strongly continuous family of isometries. -/
theorem prod {U : ℝ → H ≃ₗᵢ[ℂ] H} {w : ℝ → H} {w' e : H} {x : ℝ} (hU : ∀ v, ContinuousAt (fun t => U t v) x) (hw : HasDerivAt w w' x)
    (he : HasDerivAt (fun t => U t (w x)) e x) : HasDerivAt (fun t => U t (w t)) (e + U x w') x := by
  have k : HasDerivAt (fun t => U t (w t - w x)) (U x w') x := by
    refine hasDerivAt_iff_tendsto_slope.mpr ?_
    have := tends (V := U x) ((hU w').tendsto.mono_left (nhdsWithin_le_nhds (s := {x}ᶜ))) (hasDerivAt_iff_tendsto_slope.mp hw)
    refine this.congr fun t => ?_
    simp only [slope_def_module, sub_self, map_zero, sub_zero]
    exact ((U t).toLinearEquiv.toLinearMap.restrictScalars ℝ).map_smul _ _
  refine (he.add k).congr_of_eventuallyEq (.of_forall fun t => ?_)
  simp

/-- The chain rule for a flow. -/
theorem chain (F : Flow H) {a : ℝ → ℝ} {a' x : ℝ} {v d : H} (ha : HasDerivAt a a' x) (hd : HasDerivAt (fun t => F.u t v) d 0) :
    HasDerivAt (fun t => F.u (a t) v) (F.u (a x) (a' • d)) x := by
  have h := iso (F.u (a x)) (HasDerivAt.scomp_of_eq (h := fun t => a t - a x) x hd (ha.sub_const _) (sub_self _).symm)
  refine h.congr_of_eventuallyEq (.of_forall fun t => ?_)
  simp only [Function.comp]
  rw [← F.add, add_sub_cancel]

/-- Two flows with the same derivative on a dense set that one of them keeps are equal. -/
theorem unique (F G : Flow H) (D : Set H) (hD : Dense D) (keep : ∀ v ∈ D, ∀ t, F.u t v ∈ D)
    (der : ∀ v ∈ D, ∃ a, HasDerivAt (fun t => F.u t v) a 0 ∧ HasDerivAt (fun t => G.u t v) a 0) (t : ℝ) (v : H) : F.u t v = G.u t v := by
  refine congrFun (Continuous.ext_on hD (F.u t).continuous (G.u t).continuous fun v hv => ?_) v
  have k : ∀ x, HasDerivAt (fun t => G.u (-t) (F.u t v)) 0 x := fun x => by
    obtain ⟨a, h1, h2⟩ := der _ (keep v hv x)
    have f : HasDerivAt (fun t => F.u t v) a x := by
      have := HasDerivAt.scomp_of_eq (h := fun t => t - x) x h1 ((hasDerivAt_id x).sub_const x) (sub_self x).symm
      rw [one_smul] at this
      refine this.congr_of_eventuallyEq (.of_forall fun t => ?_)
      simp only [Function.comp]
      rw [← F.add, sub_add_cancel]
    have := prod (U := fun t => G.u (-t)) (fun v => ((G.cont v).comp continuous_neg).continuousAt) f (chain G (hasDerivAt_neg x) h2)
    rwa [← map_add, neg_one_smul, neg_add_cancel, map_zero] at this
  have := is_const_of_deriv_eq_zero (fun x => (k x).differentiableAt) (fun x => (k x).deriv) t 0
  simp only [neg_zero, zero] at this
  rw [← u_neg G t (F.u t v), this]

end Recon.FD
