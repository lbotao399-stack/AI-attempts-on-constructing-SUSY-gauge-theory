import ChargeLimit.WardScore

/-! The two-point Cauchy inequality at any separating time.
A zero reflected reading kills every later spectator. -/
noncomputable section
open Paper Filter Set MeasureTheory Complex
open scoped SchwartzMap Topology ContDiff InnerProductSpace
namespace ChargeLimit.LatticeWard
open Ordered
open Physical (partialTest)
variable {T : QuantumTheory} {L : Regulators} {k : ℕ}
open Physical (kin vacuum divCurrent partial_eq partial_compact TestFamily conserved)
open Tubes
variable {D : Data} {a b : Paper.Field} {f g : Test} {z y : ℂ} {α : Fin 4} {t : ℝ}

def spectator (D : Data) (a : Paper.Field) (t : ℝ) (f : Test) :=
  ∑ b, conjugation a b * pairAt D a b f (across t f)

def leftVector (W : IsWightman T) (a : Paper.Field) (t : ℝ) (n : ℕ)
    (hf : HasCompactSupport (⇑f)) : T.domain :=
  Physical.dagger T a (wave t n hf) (vacuum (kin W))

lemma left_action (W : IsWightman T) (a : Paper.Field) (t : ℝ) (n : ℕ)
    (hf : HasCompactSupport (⇑f)) (v : T.domain) :
    ⟪(leftVector W a t n hf:T.H),(v:T.H)⟫_ℂ =
      ⟪T.vacuum,(T.field a (wave t n hf) v : T.H)⟫_ℂ :=
  Physical.field_adj (kin W) a _ _ v

lemma left_limit (W : IsWightman T) (a : Paper.Field) (hf : Late t f) :
    Tendsto (fun n => ⟪(leftVector W a t n hf.1:T.H),(leftVector W a t n hf.1:T.H)⟫_ℂ)
      atTop (𝓝 (spectator (sector T) a t f)) := by
  simp only [left_action]
  have he := tendsto_finsetSum Finset.univ fun b _ =>
    (centered W a b (before hf hf.across) t).const_mul (conjugation a b)
  refine he.congr ?_
  intro n
  simp only [leftVector,Physical.dagger,LinearMap.sum_apply,LinearMap.smul_apply,
    map_sum,map_smul,Submodule.coe_sum,Submodule.coe_smul,inner_sum,inner_smul_right]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hw : wave t n (before hf hf.across).right = mirror (wave t n hf.1) :=
    wave_across t hf.1 n
  rw [hw]

theorem reflection_inequality (W : IsWightman T) (z y : ℂ) (α : Fin 4)
    (a : Paper.Field) (hf : Late t f) (hg : Early t g) :
    ‖mixed (sector T) z y α a f g‖ ^ 2 ≤
      (spectator (sector T) a t f).re * (score (sector T) z y α t g).re := by
  apply le_of_tendsto_of_tendsto' ((mixed_limit W z y α a hf hg).norm.pow 2)
    ((Complex.continuous_re.continuousAt.tendsto.comp (left_limit W a hf)).mul
      (Complex.continuous_re.continuousAt.tendsto.comp (score_limit W z y α hg)))
  intro n
  rw [Function.comp_apply,Function.comp_apply,hilbert_square T,
    hilbert_square T,← left_action W,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

theorem kills (W : IsWightman T) (a : Paper.Field) (hf : Late t f) (hg : Early t g)
    (he : (score (sector T) z y α t g).re = 0) : mixed (sector T) z y α a f g = 0 := by
  have h := reflection_inequality W z y α a hf hg
  rw [he,mul_zero] at h
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (mixed (sector T) z y α a f g)])

end ChargeLimit.LatticeWard
