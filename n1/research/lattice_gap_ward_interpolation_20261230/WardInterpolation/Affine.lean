import WardInterpolation.Finite

/-!
# Fitting a current with one free complex coefficient

Two unrelated blocks may have different dimensions, observations and
input labels. Only the coefficient of the current is tied between them.
It need not be bounded as the tolerance goes to zero.
-/

noncomputable section
open Filter
open scoped Topology
namespace WardInterpolation

variable {V W E F : Type*}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Move the common coefficient into a single column of a larger system. -/
def coupled (a : V →ₗ[ℂ] (Site → E)) (c : Site → E)
    (f : W →ₗ[ℂ] (Site → F)) (g : Site → F) :
    (ℂ × V × W) →ₗ[ℂ] (Site → E × F) where
  toFun v i := (a v.2.1 i - v.1 • c i, f v.2.2 i - v.1 • g i)
  map_add' x y := by
    funext i
    apply Prod.ext <;>
      simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, map_add, add_smul] <;> abel
  map_smul' z x := by
    funext i
    apply Prod.ext <;>
      simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply,
        smul_eq_mul, smul_sub, smul_smul]

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

/-- The complex parameter can be chosen before the tolerance, jointly
on two blocks. The two coefficient vectors remain independent. -/
theorem freeze_pair (a : V →ₗ[ℂ] (Site → E)) (b c : Site → E)
    (f : W →ₗ[ℂ] (Site → F)) (d g : Site → F)
    (h : ∀ ε : ℝ, 0 < ε → ∃ z : ℂ,
      closeAt a (b + z • c) ε ∧ closeAt f (d + z • g) ε) :
    ∃ z : ℂ, (∀ ε : ℝ, 0 < ε → closeAt a (b + z • c) ε) ∧
      ∀ ε : ℝ, 0 < ε → closeAt f (d + z • g) ε := by
  let t (i : Site) := (b i, d i)
  have res (z : ℂ) (x : V) (y : W) (i : Site) :
      t i - coupled a c f g (z, x, y) i =
        ((b + z • c) i - a x i, (d + z • g) i - f y i) := by
    change (b i - (a x i - z • c i), d i - (f y i - z • g i)) =
      (b i + z • c i - a x i, d i + z • g i - f y i)
    congr 1 <;> abel
  have step (ε : ℝ) (hε : 0 < ε) :
      ∃ v, ∀ᶠ i in tailFilter, ‖t i - coupled a c f g v i‖ < ε := by
    obtain ⟨z, ⟨x, hx⟩, y, hy⟩ := h ε hε
    refine ⟨(z, x, y), ?_⟩
    filter_upwards [hx, hy] with i hi hj
    rw [res, Prod.norm_def]
    exact max_lt hi hj
  obtain ⟨⟨z, x, y⟩, hv⟩ := block_closure (coupled a c f g) t step
  have both (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ i in tailFilter, ‖(b + z • c) i - a x i‖ < ε ∧ ‖(d + z • g) i - f y i‖ < ε := by
    filter_upwards [Metric.tendsto_nhds.mp hv ε hε] with i hi
    rw [dist_zero_right, Pi.sub_apply, res, Prod.norm_def] at hi
    exact max_lt_iff.mp hi
  exact ⟨z, fun ε hε => ⟨x, (both ε hε).mono fun _ hi => hi.1⟩,
    fun ε hε => ⟨y, (both ε hε).mono fun _ hi => hi.2⟩⟩

/-- Each feasible set on the parameter line is empty, a singleton,
or the whole line. No estimate on the inverse observation map enters. -/
theorem full_line (a : V →ₗ[ℂ] (Site → E)) (b c : Site → E)
    (x y : ℂ) (ne : x ≠ y)
    (hx : ∀ ε : ℝ, 0 < ε → closeAt a (b + x • c) ε)
    (hy : ∀ ε : ℝ, 0 < ε → closeAt a (b + y • c) ε) (z : ℂ) :
    ∀ ε : ℝ, 0 < ε → closeAt a (b + z • c) ε := by
  let U := LinearMap.range ((germ E).comp a)
  have criterion (w : ℂ) :
      (∀ ε : ℝ, 0 < ε → closeAt a (b + w • c) ε) ↔
        germ E b + w • germ E c ∈ U := by
    rw [← map_smul, ← map_add]
    constructor
    · intro h
      obtain ⟨v, hv⟩ := block_closure a (b + w • c) h
      exact ⟨v, (germ_eq.mpr hv).symm⟩
    · rintro ⟨v, hv⟩ ε hε
      have e : germ E (b + w • c) = germ E (a v) := hv.symm
      refine ⟨v, ?_⟩
      simpa only [Pi.sub_apply, dist_zero_right] using
        Metric.tendsto_nhds.mp (germ_eq.mp e) ε hε
  have h₁ := (criterion x).mp hx
  have h₂ := (criterion y).mp hy
  have hd : (x - y) • germ E c ∈ U := by
    rw [sub_smul]
    simpa only [add_sub_add_left_eq_sub] using U.sub_mem h₁ h₂
  have hc := U.smul_mem (x - y)⁻¹ hd
  rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr ne), one_smul] at hc
  have hb : germ E b ∈ U := by
    simpa only [add_sub_cancel_right] using U.sub_mem h₁ (U.smul_mem x hc)
  exact (criterion z).mpr (U.add_mem hb (U.smul_mem z hc))

/-- Pairwise consistency suffices even for an infinite set of questions.
The diagonal pairs cover a singleton family. -/
theorem common_parameter {Q : Type*} (s : Q → ℂ → Prop)
    (line : ∀ q x y, x ≠ y → s q x → s q y → ∀ z, s q z)
    (pair : ∀ q r, ∃ z, s q z ∧ s r z) : ∃ z, ∀ q, s q z := by
  by_cases h : ∀ q, s q 0
  · exact ⟨0, h⟩
  push_neg at h
  obtain ⟨q, hq⟩ := h
  obtain ⟨x, hx, _⟩ := pair q q
  refine ⟨x, fun r => ?_⟩
  obtain ⟨y, hy, hr⟩ := pair q r
  by_cases e : x = y
  · exact e.symm ▸ hr
  · exact (hq (line q x y e hx hy 0)).elim

end WardInterpolation
end
