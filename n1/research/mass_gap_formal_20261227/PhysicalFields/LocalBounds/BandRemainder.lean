import LocalBounds.RayForms
/-! A fixed-band equivalence for two regularised common-domain
products. The small radius is uniform over both tested vectors.
The time window can depend on these vectors and on the radius. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient
open Continuum
open Displace.Terms
open scoped Matrix MatrixGroups
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {Λ : Type*} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointFamily m Λ} {q : Charges g F.grade} {ℓ : Fin 4 → Λ}
    {z : UniformGradient.Z} {w : Momentum} {v : ℂ}
    {M : PointMultiplet q.physical V τ} {R : SU2 →* (V ≃ₗ[ℂ] V)}
    {encode : Hook.S → τ} {read : ℝ → V →ₗ[ℂ] Op H}
variable {i : Λ} {x : V} {B : BoostCover.Tensor 4 0 →ₗ[ℂ] V}

    {label : Bool → V → Λ} {a one : V} {L : Finset UniformGradient.Chart}
    {A : SL2 →* (V ≃ₗ[ℂ] V)} {T : SL2 → H ≃ₗᵢ[ℂ] H}

def Compose.bandRemainder (s : Sector D) (he : 0 < e)
    (W : ℝ → ℕ → Ops D) (l : ℝ → D → D → ℂ) : Prop :=
  ∃ b : ℝ → ℝ, Tendsto b atTop (𝓝 0) ∧ (∀ᶠ t in atTop, 0 ≤ b t) ∧
    ∀ᶠ t in atTop, ∀ u v : H, ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop,
      ‖⟪s.cut.core he.le u,(W t k).act (s.cut.core he.le v)⟫_ℂ -
         l t (s.cut.core he.le u) (s.cut.core he.le v)‖ ≤ b t * ‖u‖ * ‖v‖ + δ

def Compose.bandRestored (s : Sector D) (he : 0 < e) (W : ℝ → ℕ → Ops D)
    (n : ℕ) (B : ℝ → H →L[ℂ] H) : Prop :=
  ∀ t, 0 ≤ t → ∀ u v : H,
    Tendsto (fun k => ⟪s.cut.core he.le u,(W t k).act (s.cut.core he.le v)⟫_ℂ)
      atTop (𝓝 (graphValue s n (B t) (s.cut.core he.le u) (s.cut.core he.le v)))

theorem Compose.band_pair_limit (he : 0 < e) {W : ℕ → Ops D} {X : H →L[ℂ] H}
    (lim : Tendsto (fun k => cutAt s e (W k)) atTop (𝓝 X)) (u v : H) :
    Tendsto (fun k => ⟪s.cut.core he.le u,(W k).act (s.cut.core he.le v)⟫_ℂ)
      atTop (𝓝 ⟪u,X v⟫_ℂ) := by
  have hc : Continuous (fun a : H →L[ℂ] H => ⟪u,a v⟫_ℂ) :=
    continuous_const.inner (continuous_id.clm_apply continuous_const)
  exact ((hc.tendsto X).comp lim).congr (fun _ => word_matrix s he _ _ _)

theorem Compose.band_remainder_iff (he : 0 < e) {W : ℝ → ℕ → Ops D}
    {l : ℝ → D → D → ℂ} {X Y : ℝ → H →L[ℂ] H}
    (lim : ∀ t, Tendsto (fun k => cutAt s e (W t k)) atTop (𝓝 (X t)))
    (value : ∀ t u v, ⟪u,Y t v⟫_ℂ = l t (s.cut.core he.le u) (s.cut.core he.le v)) :
    bandRemainder s he W l ↔ Tendsto (fun t => X t - Y t) atTop (𝓝 0) := by
  have test (t : ℝ) (u v : H) : Tendsto
      (fun k => ‖⟪s.cut.core he.le u,(W t k).act (s.cut.core he.le v)⟫_ℂ -
        l t (s.cut.core he.le u) (s.cut.core he.le v)‖) atTop (𝓝 ‖⟪u,(X t - Y t) v⟫_ℂ‖) := by
    rw [ContinuousLinearMap.sub_apply,inner_sub_right,value]
    exact ((band_pair_limit he (lim t) u v).sub_const _).norm
  constructor
  · rintro ⟨b,hb,hp,ht⟩
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hp,ht] with t hpos h
    exact form_norm_bound hpos fun u v =>
      le_of_forall_pos_le_add fun δ hδ => le_of_tendsto (test t u v) (h u v δ hδ)
  intro h
  refine ⟨fun t => ‖X t - Y t‖,by simpa using h.norm,
    Eventually.of_forall fun t => norm_nonneg _,Eventually.of_forall ?_⟩
  intro t u v δ hδ
  have bound : ‖⟪u,(X t - Y t) v⟫_ℂ‖ ≤ ‖X t - Y t‖ * ‖u‖ * ‖v‖ := by
    apply (norm_inner_le_norm u ((X t - Y t) v)).trans
    rw [mul_comm ‖X t - Y t‖,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((X t - Y t).le_opNorm v) (norm_nonneg u)
  exact ((test t u v).eventually (gt_mem_nhds (lt_of_le_of_lt bound
    (lt_add_of_pos_right _ hδ)))).mono fun _ hk => hk.le

theorem Compose.band_restored_iff (he : 0 < e) {W : ℝ → ℕ → Ops D}
    {n : ℕ} {B X : ℝ → H →L[ℂ] H}
    (lim : ∀ t, 0 ≤ t → Tendsto (fun k => cutAt s e (W t k)) atTop (𝓝 (X t))) :
    bandRestored s he W n B ↔ ∀ t, 0 ≤ t → restoreBand s n e (B t) = X t := by
  constructor
  · intro h t ht
    ext v
    apply ext_inner_left ℂ
    intro u
    rw [restore_matrix s he.le]
    exact tendsto_nhds_unique (h t ht u v) (band_pair_limit he (lim t ht) u v)
  intro h t ht u v
  rw [← restore_matrix s he.le,h t ht]
  exact band_pair_limit he (lim t ht) u v

#print axioms XuGap.Compose.band_pair_limit
#print axioms XuGap.Compose.band_remainder_iff
#print axioms XuGap.Compose.band_restored_iff
end XuGap
