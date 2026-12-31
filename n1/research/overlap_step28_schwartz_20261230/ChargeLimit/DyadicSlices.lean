import ChargeLimit.HeatPairing
import ChargeLimit.AnnularDecay

/-! The difference of two successive reconstructions can be evaluated
at the smaller height, with a fixed annulus rescaled to that height. -/
noncomputable section
open Paper Complex Filter
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat
open Ordered Tubes Physical
variable {k : ℕ} {H : ComplexPoints k → ℂ} {N : ℕ} {C : ℝ}

def height (n : ℕ) : ℝ := (1/2:ℝ)^n

lemma height_pos (n : ℕ) : 0 < height n := by unfold height; positivity
lemma height_le (n : ℕ) : height n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
lemma twice (n : ℕ) : 2 * height (n+1) = height n := by unfold height; rw [pow_succ]; ring
lemma height_tend : Tendsto height atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

def window (k : ℕ) : 𝓢(Bundle k,ℂ) :=
  ((unitBump (Bundle k)).hasCompactSupport.comp_left (g:=ofReal) (by simp)).toSchwartzMap
    (ofRealCLM.contDiff.comp (unitBump _).contDiff)

lemma compact_window (k : ℕ) : HasCompactSupport (⇑(window k)) :=
  (unitBump (Bundle k)).hasCompactSupport.comp_left (g:=ofReal) (by simp)

lemma window_one (k : ℕ) : ∀ᶠ ξ in 𝓝 (0:Bundle k), window k ξ = 1 :=
  (unitBump (Bundle k)).eventuallyEq_one.mono fun _ he =>
    (congrArg ofReal he).trans ofReal_one

lemma compact_scaled (k : ℕ) :
    HasCompactSupport (fun x : Bundle k => window k ((2:ℝ) • x)) :=
  (compact_window k).comp_homeomorph (Homeomorph.smulOfNeZero (2:ℝ) (by norm_num))

def larger (k : ℕ) : 𝓢(Bundle k,ℂ) :=
  (compact_scaled k).toSchwartzMap ((window k).smooth ⊤ |>.comp
    (f:=fun x : Bundle k => (2:ℝ) • x) (by fun_prop))

lemma compact_larger (k : ℕ) : HasCompactSupport (⇑(larger k)) := compact_scaled k

def annulus (k : ℕ) := masked (compact_window k) - masked (compact_larger k)

lemma compact_annulus (k : ℕ) : HasCompactSupport (⇑(annulus k)) :=
  (phase_compact (compact_window k) _).sub (phase_compact (compact_larger k) _)

lemma annulus_vanish (k : ℕ) : ∀ᶠ ξ in 𝓝 (0:Bundle k), annulus k ξ = 0 := by
  have ht : Tendsto (fun ξ : Bundle k => (2:ℝ) • ξ) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x:=𝓝 (0:Bundle k))).const_smul (2:ℝ)
  filter_upwards [window_one k,ht.eventually (window_one k)] with ξ h1 h2
  change larger k ξ = 1 at h2
  rw [annulus,sub_apply,masked,masked,phase_apply,phase_apply,h1,h2,sub_self]

def Bound.partialRead (h : Bound H N C) (n : ℕ) : Tubes.Functional k :=
  (h.frequency (vertical_tube k (height_pos n))).comp
    (multiplier (height n • ContinuousLinearMap.id ℝ _) (Heat.masked (compact_window k)))

lemma Bound.partial_apply (h : Bound H N C) (n : ℕ) (φ : 𝓢(Bundle k,ℂ)) :
    h.partialRead n φ = initial H (radial_compact (compact_window k) φ (height_pos n).ne') :=
  (h.masked _ φ (height_pos n)).symm

lemma initial_congr {φ ψ : 𝓢(Bundle k,ℂ)} {hf : HasCompactSupport (⇑φ)}
    {hg : HasCompactSupport (⇑ψ)} (he : φ = ψ) : initial H hf = initial H hg := by
  subst ψ
  rfl

lemma Bound.difference (h : Bound H N C) (n : ℕ) (φ : 𝓢(Bundle k,ℂ)) :
    h.partialRead (n+1) φ - h.partialRead n φ =
      h.frequency (vertical_tube k (height_pos (n+1))) (radial (annulus k) φ (height (n+1))) := by
  let t := height (n+1)
  have he : radial (window k) φ (height n) = radial (larger k) φ t := by
    ext ξ
    rw [radial_apply,radial_apply]
    change _ = window k ((2:ℝ) • height (n+1) • ξ) * φ ξ
    rw [smul_smul,twice]
  have hj : h.partialRead n φ =
      h.frequency (vertical_tube k (height_pos (n+1))) (radial (Heat.masked (compact_larger k)) φ t) := by
    rw [h.partial_apply]
    exact (initial_congr he).trans (h.masked (compact_larger k) φ (height_pos (n+1)))
  rw [hj,← show h.frequency (vertical_tube k (height_pos (n+1)))
      (radial (Heat.masked (compact_window k)) φ t) = h.partialRead (n+1) φ from rfl,← map_sub]
  congr 1
  ext ξ
  simp only [t,annulus,radial_apply,sub_apply,sub_mul]

end ChargeLimit.Heat
