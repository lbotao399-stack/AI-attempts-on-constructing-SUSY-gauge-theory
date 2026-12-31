import TargetReconstruction.Rotation.Rate
import TargetReconstruction.Rotation.TailProjection

/-! Decay at generic configurations suffices by continuity of the infinitesimal rotation. -/

namespace TargetReconstruction.Rotation
open Paper Tail Filter
open scoped Topology ContDiff
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {o : Ops V} {G : Points V} {T : Fin 4 → Fin 4 → V}
  {S : Fin 4 → Fin 4 → V → V} {n : Fin 4 → Fin 4 → V → ℂ}
  {k : ℕ}

private lemma balance (h : BigFlux) (ha : RightAngles o G) (hl : StressLaws o G T S n)
    (ht : GenericDecay o G T) (ρ σ : Fin 4) (hρ : ρ ≠ σ)
    (x : Fin k → Space) (u : Fin k → V) (hgen : Generic x) :
    infinitesimal G S ρ σ x u + numbers G n ρ σ x u = 0 := by
  have hx : Function.Injective x := fun _ _ e => hgen 0 (congrArg (fun p : Space => p 0) e)
  obtain ⟨Γ, hg, hne⟩ := exists_signs
  let Z := (Γ.card : ℂ) * (infinitesimal G S ρ σ x u + numbers G n ρ σ x u)
  have small (s : ℝ) (hs : 0 < s) : ‖Z‖ ≤ 256*s := by
    obtain ⟨c,hc⟩ := ht Γ hg ρ σ hρ k x u hgen
    obtain ⟨r₀,h₀,hdec⟩ := hc s hs
    obtain ⟨M,hM⟩ := Finite.bddAbove_range (fun a : Fin k × Fin 4 => |x a.1 a.2|)
    obtain ⟨r,hr⟩ := exists_gt (max M r₀)
    have hr₀ : r₀ ≤ r := (le_max_right _ _).trans hr.le
    have pos := h₀.trans_le hr₀
    have boxx (i : Fin k) (μ : Fin 4) : |x i μ| < r :=
      (hM (Set.mem_range_self (f := fun a : Fin k × Fin 4 => |x a.1 a.2|) (i,μ))).trans_lt
        ((le_max_left _ _).trans_lt hr)
    let F := field o G T Γ ρ σ x u
    have approx (p : Space) (κ : Fin 4) (hp : |p κ| = r) (μ ν : Fin 4) :
        ‖F μ ν p - c μ ν‖ ≤ s/r^4 := by
      apply (le_div_iff₀ (pow_pos pos 4)).mpr
      have e := hdec p κ (hr₀.trans_eq hp.symm) μ ν
      rw [hp] at e
      exact e
    -- Subtract the value at one face point, where symmetry is exact.
    let y := face ρ r 0
    have hy : |y ρ| = r := by simp [y, abs_of_pos pos]
    have symm := symmetric ha hl hg hx boxx ρ σ u hy
    have diff (p : Space) (κ : Fin 4) (hp : |p κ| = r) (μ ν : Fin 4) :
        ‖F μ ν p - F μ ν y‖ ≤ 2*s/r^4 := by
      rw [← sub_sub_sub_cancel_right (F μ ν p) (F μ ν y) (c μ ν)]
      refine (norm_sub_le _ _).trans ((add_le_add (approx p κ hp μ ν)
        (approx y ρ hy μ ν)).trans ?_)
      exact le_of_eq (by ring)
    obtain ⟨hi,eq⟩ := projected_flux ha hl hg hx boxx ρ σ u pos
    have bound := flux_bound F (fun μ ν => F μ ν y) ρ σ pos hs symm hi diff
    rw [h V o G T S n ha hl ρ σ hρ k x u hx r pos boxx] at eq
    change ‖(Γ.card : ℂ) * (infinitesimal G S ρ σ x u + numbers G n ρ σ x u)‖ ≤ _
    rw [← eq]
    exact bound
  by_contra bad
  have card : (Γ.card : ℂ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hne
  have pos : 0 < ‖Z‖ := norm_pos_iff.mpr (mul_ne_zero card bad)
  linarith [small (‖Z‖ / 512) (by positivity)]

private lemma number_zero (h : BigFlux) (ha : RightAngles o G) (hl : StressLaws o G T S n)
    (ht : GenericDecay o G T) (ρ σ : Fin 4) (hρ : ρ ≠ σ) (v : V) : n ρ σ v = 0 := by
  have b := balance h ha hl ht ρ σ hρ (fun _ : Fin 1 => 0) (fun _ => v)
    (fun _ _ _ _ => Subsingleton.elim _ _)
  have e : Function.update (fun _ : Fin 1 => v) 0 (S ρ σ v) = fun _ => S ρ σ v := by
    funext i
    rw [Subsingleton.elim i 0, Function.update_self]
  simpa [infinitesimal, numbers, e, hl.mean, ha.empty] using b

private lemma near_injective {x : Fin k → Space} (hx : Function.Injective x) :
    ∀ᶠ y in 𝓝 x, Function.Injective y := by
  suffices ∀ᶠ y in 𝓝 x, ∀ i j, y i = y j → i = j from this
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases e : i = j
  · exact Eventually.of_forall fun _ _ => e
  have hc : ContinuousAt (fun y : Fin k → Space => y i - y j) x :=
    (continuous_apply i).continuousAt.sub (continuous_apply j).continuousAt
  filter_upwards [hc.eventually_ne (sub_ne_zero.mpr (hx.ne e))] with y hy
  exact fun h => (hy (sub_eq_zero.mpr h)).elim

private lemma partial_continuous (ha : RightAngles o G) (u : Fin k → V)
    {x : Fin k → Space} (hx : Function.Injective x) (i : Fin k) (μ : Fin 4) :
    ContinuousAt (fun y => deriv (fun t : ℝ =>
      G k (Function.update y i (y i + t • axis μ)) u) 0) x := by
  let d : Fin k → Space := Pi.single i (axis μ)
  have hf := (ha.smooth k u).contDiffAt (near_injective hx)
  refine ((hf.continuousAt_fderiv (by simp)).clm_apply
    (continuousAt_const (y := d))).congr_of_eventuallyEq ?_
  filter_upwards [near_injective hx] with y hy
  have hd := ((ha.smooth k u).contDiffAt (near_injective hy)).differentiableAt (by simp)
  rw [← hd.lineDeriv_eq_fderiv]
  have e (t : ℝ) : Function.update y i (y i + t • axis μ) = y + t • d := by
    funext j
    by_cases hij : j = i <;> simp [d, hij]
  simp only [e, lineDeriv]

private lemma rotation_continuous (ha : RightAngles o G) (S : Fin 4 → Fin 4 → V → V)
    (ρ σ : Fin 4) (u : Fin k → V) {x : Fin k → Space} (hx : Function.Injective x) :
    ContinuousAt (fun y => infinitesimal G S ρ σ y u) x := by
  unfold ContinuousAt infinitesimal
  refine tendsto_finsetSum _ fun i _ => ?_
  have coord (μ : Fin 4) : ContinuousAt (fun y : Fin k → Space => (y i μ : ℂ)) x :=
    Complex.continuous_ofReal.continuousAt.comp
      ((EuclideanSpace.proj μ).continuous.continuousAt.comp (continuousAt_apply i x))
  have label := ((ha.smooth k (Function.update u i (S ρ σ (u i)))).contDiffAt
    (near_injective hx)).continuousAt
  exact ((((coord ρ).mul (partial_continuous ha u hx i σ)).sub
    ((coord σ).mul (partial_continuous ha u hx i ρ))).add label).tendsto

-- Give each point its own speed in every coordinate.
private def speeds (k : ℕ) (i : Fin k) : Space := WithLp.toLp 2 fun _ => (i.val : ℝ)

private lemma separate (x : Fin k → Space) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Generic (x + t • speeds k) := by
  suffices ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ μ i j,
      x i μ + t * i.val = x j μ + t * j.val → i = j from this
  refine eventually_all.mpr fun μ => eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : x i μ = x j μ
  · filter_upwards [eventually_mem_nhdsWithin] with t ht
    intro e
    rw [h] at e
    apply Fin.ext
    exact_mod_cast mul_left_cancel₀ (ne_of_gt (show 0 < t from ht)) (add_left_cancel e)
  have hc : ContinuousAt (fun t : ℝ => (x i μ + t * i.val) - (x j μ + t * j.val)) 0 := by
    fun_prop
  have hn := hc.eventually_ne (y := 0) (by simpa using sub_ne_zero.mpr h)
  filter_upwards [hn.filter_mono nhdsWithin_le_nhds] with t ht
  exact fun e => (ht (sub_eq_zero.mpr e)).elim

theorem infinitesimalFromGeneric_of (h : BigFlux) : InfinitesimalFromGeneric := by
  intro V _ _ o G T S n ha hl ht ρ σ hρ k x u hx
  have path : Tendsto (fun t : ℝ => x + t • speeds k) (𝓝[>] 0) (𝓝 x) := by
    have hc : ContinuousAt (fun t : ℝ => x + t • speeds k) 0 := by fun_prop
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) hc.tendsto
  refine tendsto_nhds_unique_of_eventuallyEq
    ((rotation_continuous ha S ρ σ u hx).tendsto.comp path) tendsto_const_nhds ?_
  filter_upwards [separate x] with t ht'
  have b := balance h ha hl ht ρ σ hρ _ u ht'
  have hn := number_zero h ha hl ht ρ σ hρ
  have z : numbers G n ρ σ (x + t • speeds k) u = 0 := by
    cases k <;> simp [numbers, hn]
  rw [z, add_zero] at b
  exact b

end
end TargetReconstruction.Rotation
