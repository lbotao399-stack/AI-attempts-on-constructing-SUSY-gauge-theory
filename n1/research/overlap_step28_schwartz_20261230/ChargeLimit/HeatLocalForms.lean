import ChargeLimit.SpatialMean
import ChargeLimit.HeatSandwich

/-! Local hypotheses on one spatially smeared sharp-time form.
Only values on compact tests at positive heat at most one enter.
At each fixed heat the local estimate extends the reading on any
fixed compact set to a continuous map on Schwartz space. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat
open Ordered Tubes
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

open Metric SchwartzKernel

def Inside (f : Profile) (R : ℝ) := tsupport f ⊆ closedBall 0 R

lemma Inside.compact {f : Profile} {R : ℝ} (h : Inside f R) : HasCompactSupport (⇑f) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) h

def LocalBound (L : ℝ → Profile → EndOp E) (R : ℝ) (N j : ℕ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ e, Scale e → ∀ f, Inside f R → ∀ M : ℝ, 0 ≤ M →
    (∀ n ≤ j, ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ M) → ‖L e f‖ ≤ C * e⁻¹ ^ N * M

structure Smeared (K : Flow E) where
  read : ℝ → Profile → EndOp E
  add : ∀ e, Scale e → ∀ f g : Profile, HasCompactSupport (⇑f) → HasCompactSupport (⇑g) →
    read e (f+g) = read e f + read e g
  scale : ∀ e, Scale e → ∀ (c : ℂ) (f : Profile), HasCompactSupport (⇑f) →
    read e (c • f) = c • read e f
  bounds : ∀ R, 0 < R → ∃ N j C, LocalBound read R N j C
  move : ∀ e s, 0 < e → 0 < s → e+s ≤ 1 → ∀ f : Profile,
    HasCompactSupport (⇑f) → ∀ a, read (e+s) (translate a f) = K.sand s a (read e f)

lemma local_cut (R : ℝ) (hR : 0 < R) :
    ∃ L : Profile →L[ℂ] Profile, (∀ f, Inside (L f) (R+1)) ∧ ∀ f, Inside f R → L f = f := by
  let b : ContDiffBump (0:Three) := ⟨R,R+1,hR,lt_add_one _⟩
  let g : Profile := (b.hasCompactSupport.comp_left (g:=Complex.ofReal) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)
  refine ⟨multiplier (ContinuousLinearMap.id ℝ Three) g,fun f => ?_,fun f hf => ?_⟩
  · apply closure_minimal _ isClosed_closedBall
    intro x hx
    rw [Function.mem_support,mult_apply] at hx
    have hb : x ∈ Function.support b := Complex.ofReal_ne_zero.mp (left_ne_zero_of_mul hx)
    rw [b.support_eq] at hb
    exact ball_subset_closedBall hb
  · ext x
    rw [mult_apply]
    by_cases hx : x ∈ tsupport f
    · change (b x:ℂ) * f x = f x
      rw [b.one_of_mem_closedBall (hf hx),Complex.ofReal_one,one_mul]
    rw [image_eq_zero_of_notMem_tsupport hx,mul_zero]

namespace Smeared
variable {K : Flow E} (A : Smeared K) {e R : ℝ}

theorem local_extension (he : Scale e) (hR : 0 < R) :
    ∃ L : Profile →L[ℂ] EndOp E, ∀ f, Inside f R → L f = A.read e f := by
  obtain ⟨P,hP,hf⟩ := local_cut R hR
  obtain ⟨N,j,C,hC,hb⟩ := A.bounds (R+1) (by positivity)
  let L : Profile →ₗ[ℂ] EndOp E :=
    { toFun := fun f => A.read e (P f)
      map_add' := fun f g => by
        rw [map_add,A.add _ he _ _ (hP f).compact (hP g).compact]
      map_smul' := fun c f => by rw [map_smul,A.scale _ he _ _ (hP f).compact]; rfl }
  have hc : Continuous L := by
    apply continuous_of_continuousAt_zero L
    rw [ContinuousAt,map_zero]
    have ht := (((continuous_sn j).comp P.continuous).tendsto 0).const_mul (C * e⁻¹ ^ N)
    simp only [Function.comp_apply,map_zero,mul_zero] at ht
    exact squeeze_zero_norm (fun f => hb e he (P f) (hP f) _ (sn_nonneg j _)
      (fun _ hn _ => norm_iteratedFDeriv_le_sn hn _ _)) ht
  exact ⟨⟨L,hc⟩,fun f h => congrArg (A.read e) (hf f h)⟩

end Smeared
end ChargeLimit.Heat
