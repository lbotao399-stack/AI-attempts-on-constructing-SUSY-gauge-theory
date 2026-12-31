import ChargeLimit.IntrinsicTotal

/-! A finite estimator for a countable family of consistent
complex linear equations. The approximations may violate every
equation at every finite stage. The number of terms may grow
arbitrarily fast relative to the pointwise convergence. -/
noncomputable section
open Paper Filter
open scoped Topology
namespace ChargeLimit.Intrinsic
open Ordered Physical
open Coordinates (Stage nested nested_iff Track)
variable {ι : Type*} {l : Filter ι} {x y u v : ℂ} {f g : ι → ℂ}
variable {a b : ℕ → ℂ} {r q : ι → ℕ → ℂ} {m : ι → ℕ}

def denominator (n : ℕ) (a b : ℕ → ℂ) := subtotal n (fun j => share (a j) (b j))

def estimate (n : ℕ) (a b : ℕ → ℂ) :=
  subtotal n (fun j => shareValue (a j) (b j)) / (denominator n a b : ℂ)

theorem estimate_limit (hm : Tendsto m l atTop)
    (hr : ∀ j, Tendsto (fun i => r i j) l (𝓝 (a j)))
    (hq : ∀ j, Tendsto (fun i => q i j) l (𝓝 (b j)))
    (ha : ∃ j, a j ≠ 0) (he : ∀ j, b j = a j * u) :
    (∀ᶠ i in l, 0 < denominator (m i) (r i) (q i)) ∧
    Tendsto (fun i => estimate (m i) (r i) (q i)) l (𝓝 u) := by
  have hd : Tendsto (fun i => denominator (m i) (r i) (q i)) l (𝓝 (mass a b)) :=
    subtotal_limit hm (r:=fun i j => share (r i j) (q i j))
      (fun _ _ => share_bound _ _) (fun j => (share_limits (hr j) (hq j)).1)
  have hv : Tendsto (fun i => subtotal (m i) (fun j => shareValue (r i j) (q i j)))
      l (𝓝 (signal a b)) :=
    subtotal_limit hm (r:=fun i j => shareValue (r i j) (q i j))
      (fun _ _ => value_bound _ _) (fun j => (share_limits (hr j) (hq j)).2)
  have hp := mass_pos ha b
  have hn := Complex.ofReal_ne_zero.mpr hp.ne'
  have hl := hv.div (Complex.continuous_ofReal.continuousAt.tendsto.comp hd) hn
  rw [exact_signal he,mul_div_cancel_left₀ _ hn] at hl
  exact ⟨hd.eventually (lt_mem_nhds hp),hl⟩

end ChargeLimit.Intrinsic
