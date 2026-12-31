import TargetReconstruction.Cone.Star
import TargetReconstruction.FluxInputs.Bump

namespace TargetReconstruction.Cone
open Matrix Complex MeasureTheory Filter Paper Function
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
noncomputable section
namespace Variation
open Words
open Flux (hit)
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
    {k : ℕ} {x : Fin k → Space} {u : Fin k → V} {i j : Fin k}
variable {d : Fin 4 → Module.End ℂ V} {D : Module.End ℂ V} {J : Fin 4 → V}

open Flux (Conserved)
open Flux.Bump
variable {f : Space → ℝ}

-- Adapted from FluxInputs.BumpCurrent and FluxInputs.Bump. Only smoothness
-- away from collisions is needed to apply the divergence theorem.
/-- Varying the inserted point preserves smoothness away from the other points. -/
theorem smoothInsert (E : RightAngles o G) (hx : Function.Injective x)
    {p : Space} (hp : p ∉ Set.range x) (μ : Fin 4) :
    ContDiffAt ℝ ∞ (Flux.Bump.corr G J x u μ) p := by
  have h : ContDiff ℝ ∞ (fun q : Space => (Fin.cons q x : Fin (k+1) → Space)) := by
    apply contDiff_pi.mpr
    intro i
    cases i using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact contDiff_id
    | succ j => simp only [Fin.cons_succ]; exact contDiff_const
  have hs : ContDiffOn ℝ ∞ (Flux.Bump.corr G J x u μ) (Set.range x)ᶜ :=
    (E.smooth (k+1) (Fin.cons (J μ) u)).comp h.contDiffOn
      (fun _ hq => Fin.cons_injective_iff.mpr ⟨hq, hx⟩)
  exact hs.contDiffAt ((Set.finite_range x).isClosed.isOpen_compl.mem_nhds hp)

/-- The conservation equation in the first slot gives the desired weighted sum. -/
theorem zeroDiv (E : RightAngles o G) (hc : Conserved G J) (hx : Function.Injective x)
    {p : Space} (hp : p ∉ Set.range x) : div (field G J x u) p = 0 := by
  have h := hc (k+1) 0 (Fin.cons (J 0) u) (Fin.cons p x)
    (Fin.cons_injective_iff.mpr ⟨hp, hx⟩)
  simp only [Fin.cons_zero, Fin.update_cons_zero] at h
  have hz := congrArg (fun z : ℂ => -I * z) h
  simp only [Finset.mul_sum, mul_zero] at hz
  refine Eq.trans (Finset.sum_congr rfl fun μ _ => ?_) hz
  have hd := (smoothInsert (J := J) (u := u) E hx hp μ).differentiableAt (by simp)
  unfold field
  rw [fderiv_const_mul hd, _root_.smul_apply, smul_eq_mul,
    ← hd.lineDeriv_eq_fderiv, ← mul_assoc]
  have hw : weight μ = -I * (if μ = 3 then I else 1) := by
    by_cases hm : μ = 3 <;> simp [weight, hm]
  rw [hw]
  rfl

/-- Every sufficiently small box has flux equal to the negative integral of the density. -/
theorem cutFlux (E : RightAngles o G) (hc : Conserved G J) (hx : Function.Injective x)
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f)
    (h₁ : ∀ᶠ p in 𝓝 (x i), f p = 1)
    (h₀ : ∀ j, j ≠ i → ∀ᶠ p in 𝓝 (x j), f p = 0) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), boxFlux G J (x i) s x u =
      -∑ μ, weight μ * ∫ p, (fderiv ℝ f p (EuclideanSpace.single μ 1) : ℂ) *
        Flux.Bump.corr G J x u μ p := by
  have hu (μ : Fin 4) (p : Space) (hp : p ∉ Set.range x) :
      ContDiffAt ℝ ∞ (field G J x u μ) p :=
    contDiffAt_const.mul (smoothInsert E hx hp μ)
  have hz (j : Fin k) : ∃ a : ℝ, ∀ᶠ p in 𝓝 (x j), f p = a := by
    by_cases hj : j = i
    · subst j
      exact ⟨1, h₁⟩
    exact ⟨0, h₀ j hj⟩
  have hi : Integrable (density f (field G J x u)) :=
    integrable_finsetSum _ fun μ _ => integrable_term hf hs hz hu μ
  filter_upwards [self_mem_nhdsWithin, small_cube h₁] with s hs' hbox
  have hr : 0 < s := hs'
  obtain ⟨g, hg, hgs, hgz, he, he'⟩ := excise hr hf hs h₀
  rw [← integral_density hf hs hz hu]
  symm
  refine (exterior (F := fun μ => g • field G J x u μ)
    (fun μ => smooth_mul (hu μ) hg hgz) (fun _ => hgs.smul_right)
    (x i) hr hi ?_ ?_).trans (surface hr ?_)
  · intro y hy
    simp [density, (zero_near (hbox y hy)).eq_of_nhds]
  · intro y hy
    rw [div_mul hg hgz hu (fun _ hp => zeroDiv E hc hx hp)]
    simp only [density, (he' y hy).fderiv_eq]
  · intro y hy hd
    exact (he _ hd).trans (hbox y hy).self_of_nhds



theorem conserved (hd : Derives G d) (h : Flows o G d J D) : Conserved G J := by
  intro k i u x hx
  have e := h.conserved k i u x hx
  rw [MultilinearMap.map_update_sum] at e
  rw [← e]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [(hd μ (J μ) k i u x hx).deriv, MultilinearMap.map_update_smul, smul_eq_mul]

theorem cutoffLaw (E : RightAngles o G) (hd : Derives G d) (h : Flows o G d J D) : Flux.Bump o G J D := by
  intro k u x hx i f hf hs h₁ h₀
  exact tendsto_nhds_unique tendsto_const_nhds
    ((h.flux k u x hx i).congr' (cutFlux E (conserved hd h) hx hf hs h₁ h₀))

theorem cutoff (hx : Injective x) (i : Fin k) : ∃ f : Space → ℝ,
    ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ (∀ᶠ p in 𝓝 (x i), f p = 1) ∧
    ∀ j, j ≠ i → ∀ᶠ p in 𝓝 (x j), f p = 0 := by
  have he : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ j, j ≠ i → r < dist (x j) (x i) := by
    simp only [eventually_all]
    exact fun _ hj => eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (dist_pos.mpr (hx.ne hj)))
  obtain ⟨r,hr,h⟩ := (he.and self_mem_nhdsWithin).exists
  have hp : 0 < r := h
  let b : ContDiffBump (x i) := ⟨r/2,r,half_pos hp,half_lt_self hp⟩
  refine ⟨b,b.contDiff,b.hasCompactSupport,b.eventuallyEq_one,fun j hj => ?_⟩
  filter_upwards [(continuous_id.dist (continuous_const (y := x i))).continuousAt.eventually
    (lt_mem_nhds (hr j hj))] with p h
  exact b.zero_of_le_dist (le_of_lt h)

def pre (o : Ops V) (i : Fin k) (u : Fin k → V) (n : Fin k) := if n < i then o.par (u n) else u n

theorem hitPre (o : Ops V) (D : Module.End ℂ V) (i : Fin k) (u : Fin k → V) (v : V) :
    hit o D i (update (pre o i u) i v) = update u i (D v) := by
  funext n
  by_cases h : n = i
  · simp [hit,h]
  simp only [hit,h,update_of_ne h,pre]
  split <;> simp [twice]

theorem bumpAt (B : Flux.Bump o G J D) (hx : Injective x) (u : Fin k → V) (v : V)
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (h₁ : ∀ᶠ p in 𝓝 (x i), f p = 1)
    (h₀ : ∀ j, j ≠ i → ∀ᶠ p in 𝓝 (x j), f p = 0) :
    -(∑ μ, weight μ * ∫ p, (fderiv ℝ f p (axis μ) : ℂ) *
      G (k+1) (Fin.cons p x) (Fin.cons (J μ) (update (pre o i u) i v))) = G k x (update u i (D v)) := by
  rw [← hitPre o D]
  exact B k _ x hx i f hf hs h₁ h₀

theorem outside (h₁ : ∀ᶠ p in 𝓝 (x i), f p = 1)
    (h₀ : ∀ j, j ≠ i → ∀ᶠ p in 𝓝 (x j), f p = 0)
    (μ : Fin 4) {p : Space} (hp : p ∈ tsupport (fun q => fderiv ℝ f q (axis μ))) : p ∉ Set.range x := by
  rintro ⟨j,rfl⟩
  have h : fderiv ℝ f =ᶠ[𝓝 (x j)] 0 := by
    by_cases e : j = i
    · subst j; exact zero_near h₁
    exact zero_near (h₀ j e)
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hp
  filter_upwards [h] with q hq
  simp [hq]

theorem null (B : Flux.Bump o G J D) (v : V) (hv : IsNull G v) : IsNull G (D v) := by
  intro k i u x hx
  obtain ⟨f,hf,hs,h₁,h₀⟩ := cutoff hx i
  rw [← bumpAt B hx u v hf hs h₁ h₀, neg_eq_zero]
  refine Finset.sum_eq_zero fun μ _ => ?_
  rw [← integral_const_mul]
  apply integral_eq_zero_of_ae
  refine Eventually.of_forall fun p => ?_
  by_cases hp : fderiv ℝ f p (axis μ) = 0
  · simp [hp]
  have hi := Fin.cons_injective_iff.mpr ⟨outside h₁ h₀ μ (subset_tsupport _ hp),hx⟩
  simp only [Fin.cons_update,hv _ _ _ _ hi,mul_zero,Pi.zero_apply]

theorem parInsert (E : RightAngles o G) (v : V) (hv : o.par v = -v)
    {p : Space} (hi : Injective (Fin.cons p x)) (w : Fin k → V) :
    G (k+1) (Fin.cons p x) (Fin.cons v (o.par ∘ w)) =
      -G (k+1) (Fin.cons p x) (Fin.cons v w) := by
  have h := parG E hi (Fin.cons v w)
  have eq : o.par ∘ (Fin.cons v w : Fin (k+1) → V) =
      update (Fin.cons v (o.par ∘ w)) 0 (-v) := by
    funext n
    cases n using Fin.cases <;> simp [hv]
  rw [eq,MultilinearMap.map_update_neg,Fin.update_cons_zero] at h
  exact neg_eq_iff_eq_neg.mp h

theorem parUpdate (o : Ops V) (u : Fin k → V) (i : Fin k) (v : V) :
    o.par ∘ update u i v = update (o.par ∘ u) i (o.par v) := by
  funext j
  by_cases e : j = i <;> simp [e]

theorem odd (E : RightAngles o G) (B : Flux.Bump o G J D) (h : ∀ μ, o.par (J μ) = -J μ) (v : V) :
    IsNull G (o.par (D v) + D (o.par v)) := by
  intro k i u x hx
  obtain ⟨f,hf,hs,h₁,h₀⟩ := cutoff hx i
  rw [MultilinearMap.map_update_add,← parG E hx (update u i (o.par (D v))),parUpdate,twice,
    ← bumpAt B hx _ _ hf hs h₁ h₀,← bumpAt B hx u _ hf hs h₁ h₀,add_eq_zero_iff_eq_neg,
    neg_neg,neg_eq_iff_eq_neg,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← mul_neg,← integral_neg]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only
  by_cases hp : fderiv ℝ f p (axis μ) = 0
  · simp [hp]
  have hi := Fin.cons_injective_iff.mpr ⟨outside h₁ h₀ μ (subset_tsupport _ hp),hx⟩
  have he : update (pre o i (o.par ∘ u)) i v =
      o.par ∘ update (pre o i u) i (o.par v) := by
    rw [parUpdate,twice]
    congr 1
    funext n
    by_cases h : n < i <;> simp [pre,h]
  rw [he,parInsert E _ (h μ) hi,mul_neg]

end Variation
end
end TargetReconstruction.Cone
