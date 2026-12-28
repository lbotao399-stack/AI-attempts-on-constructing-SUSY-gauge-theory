import XuGap.CoreResolvent

/-!
# Transfer of graph invariance to a single parameter

Fix t. A field with large energy order may admit the direct approximation
argument only at s = a t with a tiny positive a. A fixed point iteration
then preserves its graph at t. Neither a lower bound for a nor a common
order over the family of fields is needed.
-/
noncomputable section
open Filter Topology
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} {T : Module.End ℂ D} {s t a : ℝ} {R S : H →L[ℂ] H}

def resolventStep (S : H →L[ℂ] H) (a : ℝ) (x : H) : ℕ → H
  | 0 => 0
  | n+1 => S ((a : ℂ) • x + ((1-a : ℝ) : ℂ) • resolventStep S a x n)

theorem residual_bound (h : CoreResolvent T t R) (k : CoreResolvent T s S)
    (ha : s = a*t) (hb : a ≤ 1) (x : H) (n : ℕ) :
    ‖resolventStep S a x n - R x‖ ≤ (1-a)^n * ‖R x‖ := by
  induction n with
  | zero => simp [resolventStep]
  | succ n ih =>
    have hc := sub_nonneg.mpr hb
    let u := ((1-a : ℝ) : ℂ)
    have he : resolventStep S a x (n+1) - R x =
        S (u • (resolventStep S a x n - R x)) := by
      have heq : u • (resolventStep S a x n - R x) =
          ((a : ℂ) • x + u • resolventStep S a x n) - ((a : ℂ) • x + u • R x) := by
        rw [smul_sub]
        abel
      rw [heq,map_sub]
      exact congrArg (fun y => resolventStep S a x (n+1) - y) (h.parameter k ha x).symm
    rw [he,pow_succ',mul_assoc]
    refine (k.contract _).trans ?_
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left ih hc

theorem resolventStep_limit (h : CoreResolvent T t R) (k : CoreResolvent T s S)
    (ha : s = a*t) (hp : 0 < a) (hb : a ≤ 1) (x : H) :
    Tendsto (resolventStep S a x) atTop (𝓝 (R x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (residual_bound h k ha hb x) ?_
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hb)
      (sub_lt_self (1 : ℝ) hp)).mul_const ‖R x‖

theorem FieldGraph.limit_pair (F : FieldGraph H) {v w : ℕ → H} {x y : H}
    (hv : Tendsto v atTop (𝓝 x)) (hw : Tendsto w atTop (𝓝 y))
    (hs : ∀ n, F.Rel (v n) (w n)) : F.Rel x y := by
  have h : Tendsto (fun n => graphPair (v n) (w n)) atTop (𝓝 (graphPair x y)) :=
    ((WithLp.prod_continuous_equiv_symm 2 H H).tendsto _).comp (hv.prodMk_nhds hw)
  exact F.closed.mem_of_tendsto h (Eventually.of_forall hs)

theorem CoreResolvent.transfer (h : CoreResolvent T t R) (k : CoreResolvent T s S)
    (ha : s = a*t) (hp : 0 < a) (hb : a ≤ 1)
    (F : FieldGraph H) (hs : F.Stable S S) : F.Stable R R := by
  intro x y hxy
  apply F.limit_pair (resolventStep_limit h k ha hp hb x) (resolventStep_limit h k ha hp hb y)
  intro n
  induction n with
  | zero => exact F.space.zero_mem
  | succ n ih =>
    rw [resolventStep,resolventStep]
    apply hs
    exact F.space.add_mem (F.space.smul_mem (a : ℂ) hxy)
      (F.space.smul_mem ((1-a : ℝ) : ℂ) ih)

theorem CoreField.stable_of_rel (F : CoreField D) (d : Dense (D : Set H))
    (h : ∀ x : D, (F.closure d).Rel (R x) (R (F.act x))) :
    (F.closure d).Stable R R := by
  have he := WithLp.prod_continuous_equiv 2 H H
  have hc : Continuous (graphAction R R) :=
    (WithLp.prod_continuous_equiv_symm 2 H H).comp
      ((R.continuous.comp he.fst).prodMk (R.continuous.comp he.snd))
  have hi : Set.MapsTo (graphAction R R) (LinearMap.range F.embed) F.relation := by
    rintro _ ⟨x,rfl⟩
    exact h x
  have hs : _root_.closure (LinearMap.range F.embed : Set (GraphSpace H)) ⊆
      graphAction R R ⁻¹' (F.relation : Set (GraphSpace H)) :=
    closure_minimal hi ((F.closure d).closed.preimage hc)
  exact fun x y hxy => hs (show graphPair x y ∈ F.relation from hxy)

#print axioms XuGap.residual_bound
#print axioms XuGap.resolventStep_limit
#print axioms XuGap.FieldGraph.limit_pair
#print axioms XuGap.CoreResolvent.transfer
#print axioms XuGap.CoreField.stable_of_rel

end XuGap
