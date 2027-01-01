import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Order.Filter.Curry

/-!
# Approximation of a finite block on the ordered tail

The data and the columns need not be bounded or have limits. Only one
residual at a time is truncated. Thus scalar errors are never multiplied
by a potentially unbounded spectator.
-/

noncomputable section

open Filter
open scoped Topology BoundedContinuousFunction

namespace WardInterpolation

abbrev Site := ℕ × ℕ

/-- Outer index first in the quantifiers, inner limit taken first. -/
def tailFilter : Filter Site := (atTop : Filter ℕ).curry atTop

instance tail_neBot : NeBot tailFilter := by
  constructor
  intro h
  have bad : ∀ᶠ _ in tailFilter, False := by rw [h]; simp
  rw [tailFilter, eventually_curry_iff] at bad
  obtain ⟨_, bad'⟩ := bad.exists
  exact bad'.exists.elim fun _ hf => hf

section Closed

variable {B X : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [AddCommGroup X] [Module ℂ X]

/-- A linear map into a purely algebraic target with closed kernel has
closed preimage of every finite-dimensional subspace. -/
theorem closed_pullback (T : B →ₗ[ℂ] X) (h : IsClosed (LinearMap.ker T : Set B))
    (U : Submodule ℂ X) [FiniteDimensional ℂ U] : IsClosed (U.comap T : Set B) := by
  let K := LinearMap.ker T
  letI : IsClosed (K : Set B) := h
  let t := K.liftQ T le_rfl
  have inj : Function.Injective t := by
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ _ le_rfl
  let V := U.comap t
  let v : V →ₗ[ℂ] U := (t.comp V.subtype).codRestrict U fun x => x.property
  haveI : FiniteDimensional ℂ V := FiniteDimensional.of_injective v
    (fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e)))
  have cont : Continuous K.mkQ := continuous_quot_mk
  exact V.closed_of_finiteDimensional.preimage cont

end Closed

section Block

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Vanishing, with no growth condition on the ambient arrays. -/
def null (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    Submodule ℂ (Site → E) where
  carrier := {f | Tendsto f tailFilter (𝓝 0)}
  zero_mem' := tendsto_const_nhds
  add_mem' := by
    intro f g hf hg
    simpa only [add_zero] using
      (show Tendsto f tailFilter (𝓝 0) from hf).add (show Tendsto g tailFilter (𝓝 0) from hg)
  smul_mem' := by
    intro c f hf
    simpa only [smul_zero] using (show Tendsto f tailFilter (𝓝 0) from hf).const_smul c

abbrev GermSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :=
  (Site → E) ⧸ null E

def germ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    (Site → E) →ₗ[ℂ] GermSpace E := (null E).mkQ

theorem germ_eq {f g : Site → E} :
    germ E f = germ E g ↔ Tendsto (f - g) tailFilter (𝓝 0) :=
  Submodule.Quotient.eq (null E)

def boundedGerm : (Site →ᵇ E) →ₗ[ℂ] GermSpace E where
  toFun f := germ E f
  map_add' f g := map_add (germ E) (⇑f) (⇑g)
  map_smul' c f := map_smul (germ E) c (⇑f)

theorem boundedGerm_zero (f : Site →ᵇ E) :
    f ∈ LinearMap.ker (boundedGerm (E := E)) ↔ Tendsto f tailFilter (𝓝 0) :=
  Submodule.Quotient.mk_eq_zero (p := null E)

theorem closed_null : IsClosed (LinearMap.ker (boundedGerm (E := E)) : Set (Site →ᵇ E)) := by
  apply isClosed_of_closure_subset
  intro f hf
  apply (boundedGerm_zero f).mpr
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp hf (ε / 2) (half_pos hε)
  have hg' := Metric.tendsto_nhds.mp ((boundedGerm_zero g).mp hg) (ε / 2) (half_pos hε)
  filter_upwards [hg'] with n hn
  have h1 : dist (f n) (g n) < ε / 2 :=
    lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist n) hfg
  exact lt_of_le_of_lt (dist_triangle _ (g n) _) ((add_lt_add h1 hn).trans_eq (add_halves ε))

/-- A tail-small array has a uniformly small representative in its class.
The finite cutoffs may depend on the tolerance. -/
theorem clip {f : Site → E} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ᶠ i in tailFilter, ‖f i‖ < ε) :
    ∃ e : Site →ᵇ E, ‖e‖ ≤ ε ∧ (boundedGerm (E := E)) e = germ E f := by
  let g (i : Site) := if ‖f i‖ < ε then f i else 0
  have hg (i) : ‖g i‖ ≤ ε := by
    unfold g
    split
    · exact le_of_lt ‹_›
    · simpa using hε.le
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroupDiscrete g ε hg,
    (BoundedContinuousFunction.norm_le hε.le).mpr hg, ?_⟩
  change germ E g = germ E f
  apply germ_eq.mpr
  apply tendsto_const_nhds.congr'
  filter_upwards [h] with i hi
  simp [g, hi]

/-- Exact fitting modulo the ordered tail. The approximants may change
with the tolerance, with no separate bound on their coefficients. -/
theorem block_closure {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (a : V →ₗ[ℂ] (Site → E)) (b : Site → E)
    (h : ∀ ε : ℝ, 0 < ε → ∃ x, ∀ᶠ i in tailFilter, ‖b i - a x i‖ < ε) :
    ∃ x, Tendsto (b - a x) tailFilter (𝓝 0) := by
  let T := (germ E).comp a
  let U := LinearMap.range T
  let W := U.comap (boundedGerm (E := E))
  have closed : IsClosed (W : Set (Site →ᵇ E)) := closed_pullback (boundedGerm (E := E)) (closed_null (E := E)) U
  have small (ε : ℝ) (hε : 0 < ε) :
      ∃ e : Site →ᵇ E, ‖e‖ < ε ∧ germ E b - (boundedGerm (E := E)) e ∈ U := by
    obtain ⟨x, hx⟩ := h (ε / 2) (half_pos hε)
    obtain ⟨e, he, eq⟩ := clip (f := b - a x) (half_pos hε) hx
    refine ⟨e, he.trans_lt (half_lt_self hε), x, ?_⟩
    rw [eq, map_sub, sub_sub_cancel]
    rfl
  obtain ⟨e₀, _, h₀⟩ := small 1 one_pos
  have hw : e₀ ∈ W := by
    apply closed.closure_subset
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨e, he, hu⟩ := small ε hε
    refine ⟨e₀ - e, ?_, by rwa [dist_eq_norm, sub_sub_cancel]⟩
    change (boundedGerm (E := E)) (e₀ - e) ∈ U
    rw [map_sub]
    simpa only [sub_sub_sub_cancel_left] using U.sub_mem hu h₀
  have hb : germ E b ∈ U := by
    simpa only [sub_add_cancel] using U.add_mem h₀ (show (boundedGerm (E := E)) e₀ ∈ U from hw)
  obtain ⟨x, hx⟩ := hb
  exact ⟨x, germ_eq.mp hx.symm⟩

end Block

end WardInterpolation
end
