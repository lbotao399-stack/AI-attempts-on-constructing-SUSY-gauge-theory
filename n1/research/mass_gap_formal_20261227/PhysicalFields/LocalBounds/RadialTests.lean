import LocalBounds.IntegerWidth
import LocalBounds.UnitWilson
/-! Sharp scalar tests at the two actual time windows. The rate
is common to all pairs and bands, while the window index may
depend on the radius, band, vectors and tolerance. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
open Compose Continuum
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}

local notation "OpH" => H →L[ℂ] H

variable {n : ℕ} {M : ℝ} {X : ℕ → H →L[ℂ] H}
variable {Y : ℝ → ℕ → H →L[ℂ] H} {R : ℝ → ℕ → Ops D} {J : Set ℕ}

def Compose.radialError (s : Sector D) (e : ℝ) (he : 0 < e)
    (W : ℕ → Ops D) (l : H → H → ℂ) (b : ℝ) : Prop :=
  ∀ u v : H, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
    ‖⟪s.cut.core he.le u,(W j).act (s.cut.core he.le v)⟫_ℂ - l u v‖ ≤ b * ‖u‖ * ‖v‖ + ε

theorem Compose.radial_error_iff (he : 0 < e) {W : ℕ → Ops D} {B A : H →L[ℂ] H}
    (lim : Tendsto (fun j => cutAt s e (W j)) atTop (𝓝 A)) (hb : 0 ≤ M) :
    radialError s e he W (fun u v => ⟪u,B v⟫_ℂ) M ↔ ‖A - B‖ ≤ M := by
  have test (u v : H) : Tendsto
      (fun j => ‖⟪s.cut.core he.le u,(W j).act (s.cut.core he.le v)⟫_ℂ - ⟪u,B v⟫_ℂ‖)
      atTop (𝓝 ‖⟪u,(A - B) v⟫_ℂ‖) := by
    rw [ContinuousLinearMap.sub_apply,inner_sub_right]
    exact ((band_pair_limit he lim u v).sub_const _).norm
  constructor
  · intro h
    exact form_norm_bound hb fun u v =>
      le_of_forall_pos_le_add fun δ hδ => le_of_tendsto (test u v) (h u v δ hδ)
  intro h u v δ hδ
  have b : ‖⟪u,(A - B) v⟫_ℂ‖ ≤ M * ‖u‖ * ‖v‖ := by
    apply (norm_inner_le_norm u ((A - B) v)).trans
    rw [mul_comm M,mul_assoc]
    exact mul_le_mul_of_nonneg_left (((A - B).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg v))) (norm_nonneg u)
  exact ((test u v).eventually (gt_mem_nhds (lt_of_le_of_lt b
    (lt_add_of_pos_right _ hδ)))).mono fun _ hk => hk.le

def Compose.radialTests (s : Sector D) (J : Set ℕ) (R : ℝ → ℕ → Ops D) : Prop :=
  ∃ (S : Submodule ℂ (ℕ → OpH)) (_ : FiniteDimensional ℂ S) (C δ : ℝ) (r : ℕ),
    0 ≤ C ∧ 0 < δ ∧ ∀ᶠ t in atTop, ∃ y ∈ S, ∀ k ∈ J,
      radialError s ((k:ℝ)+1) (by positivity) (R t) (fun u v => ⟪u,y k v⟫_ℂ)
        (C * Real.exp (-δ*t) * (1+(k:ℝ))^r)

theorem Compose.radial_all_iff (lim : ∀ t, 0 ≤ t → integerLimit s (R t) (Y t)) :
    radialTests s univ R ↔ integerApprox Y := by
  constructor
  · rintro ⟨S,fin,C,δ,r,hC,hδ,h⟩
    refine ⟨S,fin,C,δ,r,hC,hδ,?_⟩
    filter_upwards [h,eventually_ge_atTop 0] with t ht ha
    obtain ⟨y,hy,e⟩ := ht
    refine ⟨y,hy,by positivity,fun k => ?_⟩
    exact (radial_error_iff (by positivity) (lim t ha k) (by positivity)).mp (e k (mem_univ _))
  rintro ⟨S,fin,C,δ,r,hC,hδ,h⟩
  refine ⟨S,fin,C,δ,r,hC,hδ,?_⟩
  filter_upwards [h,eventually_ge_atTop 0] with t ht ha
  obtain ⟨y,hy,_,e⟩ := ht
  refine ⟨y,hy,fun k _ => ?_⟩
  exact (radial_error_iff (by positivity) (lim t ha k) (by positivity)).mpr (e k)

theorem Compose.radial_unit_iff (lim : ∀ t, 0 ≤ t → integerLimit s (R t) (Y t)) :
    radialTests s {0} R ↔ wilsonWidth (fun t => Y t 0) := by
  constructor
  · rintro ⟨S,fin,C,δ,r,hC,hδ,h⟩
    refine ⟨S.map (LinearMap.proj 0),inferInstance,C,δ,hδ,?_⟩
    filter_upwards [h,eventually_ge_atTop 0] with t ht ha
    obtain ⟨y,hy,e⟩ := ht
    refine ⟨y 0,⟨y,hy,rfl⟩,?_⟩
    have b := e 0 rfl
    rw [show (1+((0:ℕ):ℝ))^r = 1 by simp,mul_one] at b
    exact (radial_error_iff (by positivity) (lim t ha 0) (by positivity)).mp b
  rintro ⟨S,fin,C,δ,hδ,h⟩
  let L : (OpH) →ₗ[ℂ] (ℕ → OpH) := LinearMap.pi fun _ => LinearMap.id
  refine ⟨S.map L,inferInstance,|C|,δ,0,abs_nonneg _,hδ,?_⟩
  filter_upwards [h,eventually_ge_atTop 0] with t ht ha
  obtain ⟨y,hy,e⟩ := ht
  refine ⟨L y,⟨y,hy,rfl⟩,?_⟩
  rintro k (rfl : k = 0)
  rw [pow_zero,mul_one]
  exact (radial_error_iff (by positivity) (lim t ha 0) (by positivity)).mpr
    (e.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le))

#print axioms XuGap.Compose.radial_error_iff
#print axioms XuGap.Compose.radial_all_iff
#print axioms XuGap.Compose.radial_unit_iff
end XuGap
