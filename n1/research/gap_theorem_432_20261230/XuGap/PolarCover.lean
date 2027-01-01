import XuGap.PolarCircle
import XuGap.Subdivision

/-!
# Two transverse circles on each fixed transfer patch
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

def circleRegion (z a : ℂ) : Set Momentum :=
  {k | ⟪k,spinRay (circleSpin z a)⟫_ℝ ≠ 0 ∧
    ⟪k,spinRay (circleSpin z (-a))⟫_ℝ ≠ 0}

theorem circle_open (z a : ℂ) : IsOpen (circleRegion z a) :=
  (isOpen_ne_fun (by fun_prop : Continuous fun k => ⟪k,spinRay (circleSpin z a)⟫_ℝ)
    continuous_const).inter
    (isOpen_ne_fun (by fun_prop : Continuous fun k => ⟪k,spinRay (circleSpin z (-a))⟫_ℝ)
      continuous_const)

theorem near_pole {z : ℂ} {k : Momentum} (hk : k ∈ poleRegion z) (b : ℂ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, k ∈ circleRegion z (b*t) := by
  have h (u : ℂ) : Continuous (fun t : ℝ => ⟪k,spinRay (circleSpin z (u*t))⟫_ℝ) := by
    refine continuous_const.inner (spinRay_continuous.comp ?_)
    unfold circleSpin
    fun_prop
  have g (u : ℂ) : ∀ᶠ t : ℝ in 𝓝[>] 0, ⟪k,spinRay (circleSpin z (u*t))⟫_ℝ ≠ 0 := by
    have d := (isOpen_ne_fun (h u) (continuous_const (y := (0:ℝ)))).mem_nhds (x := 0)
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    apply d
    simpa only [Set.mem_setOf_eq,Complex.ofReal_zero,mul_zero,circleSpin_zero] using hk.1
  filter_upwards [g b,g (-b)] with t h₁ h₂
  rw [neg_mul] at h₂
  exact ⟨h₁,h₂⟩

structure PolarFrame where
  z : ℂ
  t : ℝ
  positive : 0 < t
  first : PolarCircle z t
  second : PolarCircle z (Complex.I*t)

def PolarFrame.region (F : PolarFrame) :=
  poleRegion F.z ∩ circleRegion F.z F.t ∩ circleRegion F.z (Complex.I*F.t)

theorem PolarFrame.isOpen (F : PolarFrame) : IsOpen F.region :=
  ((pole_open _).inter (circle_open _ _)).inter (circle_open _ _)

theorem polar_cover {k : Momentum} (hk : k ≠ 0) :
    k ∈ ⋃ F : PolarFrame, F.region := by
  obtain ⟨z,hz⟩ := pole_exists hk
  have h := near_pole hz 1
  simp only [one_mul] at h
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,h₁,h₂⟩ := (hp.and (h.and (near_pole hz Complex.I))).exists
  obtain ⟨w⟩ := polar_circle z t
  obtain ⟨v⟩ := polar_circle z (Complex.I*t)
  exact Set.mem_iUnion.mpr ⟨⟨z,t,ht,w,v⟩,⟨hz,h₁⟩,h₂⟩

theorem polar_subdivision (χ : CompactTransfer) (h : 0 ∉ tsupport χ.f) :
    ∃ (n : ℕ) (g : Fin n → CompactTransfer) (F : Fin n → PolarFrame),
      (∀ i, tsupport (g i).f ⊆ tsupport χ.f ∩ (F i).region) ∧
      ∀ x, ∑ i, (g i).f x = χ.f x := by
  apply smooth_subdivision χ _ PolarFrame.isOpen
  exact fun k hk => polar_cover (fun he => h (he ▸ hk))

end XuGap
