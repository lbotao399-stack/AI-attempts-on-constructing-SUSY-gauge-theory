import ChargeLimit.IntrinsicRegression

/-! Finite and growing collections of imperfect measurements.
Only pointwise consistency in the library index is needed. -/
noncomputable section
open Paper Filter
open scoped Topology
namespace ChargeLimit.Intrinsic
open Ordered Physical
open Coordinates (Stage nested nested_iff Track)
variable {ι : Type*} {l : Filter ι} {x y u v : ℂ} {f g : ι → ℂ}
variable {z w : ℂ} {a : ℕ → Six} {r : ι → ℕ → Six} {m : ι → ℕ}

def fitZ (n : ℕ) (a : ℕ → Six) := estimate n (Six.det ∘ a) (Six.rhsZ ∘ a)
def fitY (n : ℕ) (a : ℕ → Six) := estimate n (Six.det ∘ a) (Six.rhsY ∘ a)
def fitW (n : ℕ) (a : ℕ → Six) :=
  Real.sqrt (estimate n (Six.weight ∘ a) (Six.energy ∘ a)).re

def Ready (n : ℕ) (a : ℕ → Six) :=
  0 < denominator n (Six.det ∘ a) (Six.rhsZ ∘ a) ∧
  0 < denominator n (Six.det ∘ a) (Six.rhsY ∘ a) ∧
  0 < denominator n (Six.weight ∘ a) (Six.energy ∘ a) ∧
  0 < fitW n a

def pool (n : ℕ) (a : ℕ → Six) : ℂ × ℂ × ℝ :=
  ((fitW n a:ℂ) * fitZ n a, (fitW n a:ℂ) * fitY n a, fitW n a)

def positive (z y w : ℂ) : ℂ × ℂ × ℝ :=
  (Ordered.phase w * z,Ordered.phase w * y,‖w‖)

lemma fit_limits (hm : Tendsto m l atTop)
    (hr : ∀ j, Approximates l (fun i => r i j) (a j))
    (hs : ∀ j, System (a j) z y w) (ha : ∃ j, (a j).good) :
    (∀ᶠ i in l, Ready (m i) (r i)) ∧
    Tendsto (fun i => fitZ (m i) (r i)) l (𝓝 (z / w)) ∧
    Tendsto (fun i => fitY (m i) (r i)) l (𝓝 (y / w)) ∧
    Tendsto (fun i => fitW (m i) (r i)) l (𝓝 ‖w‖) := by
  obtain ⟨j,hj⟩ := ha
  have hd := (hs j).invertible hj
  obtain ⟨hz,tz⟩ := estimate_limit hm (fun k => (hr k).det)
    (fun k => (hr k).rhsZ) ⟨j,hd⟩ (fun k => (hs k).regress_z)
  obtain ⟨hy,ty⟩ := estimate_limit hm (fun k => (hr k).det)
    (fun k => (hr k).rhsY) ⟨j,hd⟩ (fun k => (hs k).regress_y)
  obtain ⟨hw,tw⟩ := estimate_limit hm (fun k => (hr k).weight)
    (fun k => (hr k).energy) ⟨j,hj.2⟩ (fun k => (hs k).regress_w)
  have ht := Real.continuous_sqrt.continuousAt.tendsto.comp
    (Complex.continuous_re.continuousAt.tendsto.comp tw)
  rw [← Complex.ofReal_pow,Complex.ofReal_re,Real.sqrt_sq (norm_nonneg _)] at ht
  exact ⟨hz.and (hy.and (hw.and (ht.eventually
    (lt_mem_nhds (norm_pos_iff.mpr (hs j).nonzero))))),tz,ty,ht⟩

theorem pool_limit (hm : Tendsto m l atTop)
    (hr : ∀ j, Approximates l (fun i => r i j) (a j))
    (hs : ∀ j, System (a j) z y w) (ha : ∃ j, (a j).good) :
    (∀ᶠ i in l, Ready (m i) (r i)) ∧
    Tendsto (fun i => pool (m i) (r i)) l (𝓝 (positive z y w)) := by
  obtain ⟨h,tz,ty,tw⟩ := fit_limits hm hr hs ha
  have tc := Complex.continuous_ofReal.continuousAt.tendsto.comp tw
  have ht := (tc.mul tz).prodMk_nhds ((tc.mul ty).prodMk_nhds tw)
  rw [normalize_mul (hs 0).nonzero,normalize_mul (hs 0).nonzero] at ht
  exact ⟨h,ht⟩

end ChargeLimit.Intrinsic
