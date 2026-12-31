import ChargeLimit.Geometry
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Literal fixed-clock profiles. Neither nonemptiness of the quantified
family nor smoothness of the factors is postulated. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology ContDiff
namespace ChargeLimit.Physical

def space : X →L[ℝ] Spatial :=
  ContinuousLinearMap.pi fun i => PiLp.proj 2 (fun _ : Fin 4 => ℝ) i.castSucc

def clock : X →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 4 => ℝ) 3
def atTime (t : ℝ) : X := t • EuclideanSpace.single 3 1

@[simp] lemma space_apply (x : X) (i : Fin 3) : space x i = x i.castSucc := rfl
@[simp] lemma clock_apply (x : X) : clock x = x 3 := rfl
@[simp] lemma space_point (a : Spatial) : space (point a) = a := by ext i; simp
@[simp] lemma space_atTime (t : ℝ) : space (atTime t) = 0 := by
  ext i
  simp [atTime,Fin.ext_iff]
  omega

@[simp] lemma time_atTime (t : ℝ) : atTime t 3 = t := by
  simp [atTime]

lemma point_atTime (x : X) : point (space x) + atTime (x 3) = x := by
  ext i
  cases i using Fin.lastCases with
  | last => change (point (space x) + atTime (x 3)) 3 = x 3; simp
  | cast i =>
    change point (space x) i.castSucc + space (atTime (x 3)) i = x i.castSucc
    rw [space_atTime]
    simp

def spatialInclusion : Spatial →L[ℝ] X :=
  LinearMap.toContinuousLinearMap
    ({ toFun := point, map_add' := point_add, map_smul' := by
         intro t a
         ext i
         cases i using Fin.lastCases with
         | last => change point (t • a) 3 = t * point a 3; simp
         | cast i => simp } : Spatial →ₗ[ℝ] X)

lemma contDiff_point : ContDiff ℝ ∞ point := spatialInclusion.contDiff
lemma contDiff_atTime : ContDiff ℝ ∞ atTime := contDiff_id.smul contDiff_const

def footprint (n : ℕ) (x : X) : Spatial := (length n)⁻¹ • space x
@[simp] lemma footprint_apply (n : ℕ) (x : X) (i : Fin 3) :
    footprint n x i = x i.castSucc / length n := by
  simp [footprint,div_eq_inv_mul]

@[simp] lemma footprint_zero (x : X) : footprint 0 x = space x := by simp [length,footprint]

lemma contDiff_footprint (n : ℕ) : ContDiff ℝ ∞ (footprint n) :=
  (contDiff_const (c:=(length n)⁻¹)).smul space.contDiff

def Profile := {h : ℕ → Test // IsChargeSequence h}
instance : CoeFun Profile (fun _ => ℕ → Test) := ⟨fun h => h.val⟩

/-- The factors of an allowed profile. -/
structure Factors (h : Profile) where
  t : ℝ → ℝ
  b : Spatial → ℝ
  timeCompact : HasCompactSupport t
  integral : ∫ τ, t τ = 1
  flat : ∀ᶠ y in 𝓝 0, b y = 1
  spaceCompact : HasCompactSupport b
  eqn : ∀ n x, h n x = (↑(t (x 3) * b (footprint n x)) : ℂ)

theorem Profile.hasFactors (h : Profile) : Nonempty (Factors h) := by
  obtain ⟨t,b,ht,hi,hb,hk,he⟩ := h.property
  refine ⟨t,b,ht,hi,hb,hk,?_⟩
  intro n x
  rw [he]
  have hp : (fun i : Fin 3 => x i.castSucc / (↑n+1)) = footprint n x := by
    ext i
    simp [length]
  rw [hp]
  simp

def Profile.factors (h : Profile) : Factors h := Classical.choice h.hasFactors

theorem Profile.rescaled (h : Profile) : Rescaled h := by
  intro n x
  have hs : space (rescale n x) = footprint n x := by
    ext i
    have hi : i.castSucc ≠ (3:Fin 4) := Fin.castSucc_ne_last i
    simp [rescale_apply,hi]
  rw [h.factors.eqn, h.factors.eqn,footprint_zero,hs,rescale_apply,if_pos rfl]

@[simp] theorem Profile.real (h : Profile) (n : ℕ) : mirror (h n) = h n := by
  ext x
  simp [h.factors.eqn]

namespace Factors
variable {h : Profile} (F : Factors h)

theorem smoothTime : ContDiff ℝ ∞ F.t := by
  have he : F.t = Complex.re ∘ ⇑(h 0) ∘ atTime := by
    ext t
    have h0 := F.flat.self_of_nhds
    simp [F.eqn,h0]
  rw [he]
  exact Complex.reCLM.contDiff.comp (((h 0).smooth ⊤).comp contDiff_atTime)

theorem smoothSpace : ContDiff ℝ ∞ F.b := by
  obtain ⟨t,ht⟩ : ∃ t, F.t t ≠ 0 := by
    by_contra! hz
    have := F.integral
    simp [hz] at this
  have he : F.b = fun a => (h 0 (point a + atTime t)).re / F.t t := by
    ext a
    have ha : space (point a + atTime t) = a := by rw [map_add]; simp
    simp [F.eqn,ha,ht]
  rw [he]
  exact (Complex.reCLM.contDiff.comp (((h 0).smooth ⊤).comp
    (contDiff_point.add contDiff_const))).div_const _

end Factors

/-- Compact support follows by mapping the actual two compact supports
back into space-time. Time never acquires a factor of R+1. -/
theorem compactTest {t : ℝ → ℝ} {b : Spatial → ℝ}
    (ht : HasCompactSupport t) (hb : HasCompactSupport b) (n : ℕ) :
    HasCompactSupport fun x : X => (↑(t (x 3) * b (footprint n x)) : ℂ) := by
  let pack : ℝ × Spatial → X := fun p => point (length n • p.2) + atTime p.1
  have hc : Continuous pack :=
    (contDiff_point.continuous.comp ((continuous_const (y:=length n)).smul continuous_snd)).add
      (contDiff_atTime.continuous.comp continuous_fst)
  apply HasCompactSupport.of_support_subset_isCompact
    ((IsCompact.prod (show IsCompact (tsupport t) from ht) hb).image hc)
  intro x hx
  refine ⟨(x 3,footprint n x),⟨subset_tsupport _ ?_,subset_tsupport _ ?_⟩,?_⟩
  · intro he
    exact hx (by simp [he])
  · intro he
    exact hx (by simp [he])
  · simp only [pack,footprint,smul_inv_smul₀ (length_pos n).ne',point_atTime]

def test (t : ℝ → ℝ) (b : Spatial → ℝ) (ht : HasCompactSupport t)
    (hb : HasCompactSupport b) (dt : ContDiff ℝ ∞ t) (db : ContDiff ℝ ∞ b)
    (n : ℕ) : Test :=
  (compactTest ht hb n).toSchwartzMap (Complex.ofRealCLM.contDiff.comp
    ((dt.comp clock.contDiff).mul (db.comp (contDiff_footprint n))))

def unitBump (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : ContDiffBump (0:E) :=
  ⟨1,2,by norm_num,by norm_num⟩

def standard : Profile := by
  let τ := unitBump ℝ
  let b := unitBump Spatial
  let h := test (τ.normed volume) b (τ.hasCompactSupport_normed (μ:=volume)) b.hasCompactSupport
    (τ.contDiff_normed (μ:=volume)) b.contDiff
  refine ⟨h,τ.normed volume,b,τ.hasCompactSupport_normed (μ:=volume),τ.integral_normed (μ:=volume),
    b.eventuallyEq_one,b.hasCompactSupport,?_⟩
  intro n x
  have hp : (fun i : Fin 3 => x i.castSucc / (↑n+1)) = footprint n x := by
    ext i
    simp [length]
  rw [hp]
  change (↑(τ.normed volume (x 3) * b (footprint n x)) : ℂ) = _
  simp

instance : Nonempty Profile := ⟨standard⟩

end ChargeLimit.Physical
