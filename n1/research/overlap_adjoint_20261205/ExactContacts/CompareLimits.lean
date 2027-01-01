import ExactContacts.GridTests

/-!
# Limits compared with a vanishing multiple of one reference reading
-/

noncomputable section
namespace ExactContacts.Sampling

open MeasureTheory Filter Topology XuGap.ActualFiniteSU2OverlapU01
open XuGap.OriginalMeasure LatticeGap LatticeGap.Xi ExactContacts.Marked MagneticVacuum
variable {P : Programme} {X : Xi.Auxiliary P} {i N d : ℕ} {f g F G : GoT.Test} {q ε : ℝ}
variable {Y : Type} {l : Filter Y} {a b : Y → ℂ} {r : Y → ℝ} {z : ℂ}

theorem bounded_of_limit (h : Tendsto a l (𝓝 z)) :
    ∃ M : ℝ, ∀ᶠ y in l, ‖a y‖ ≤ M :=
  ⟨‖z‖+1,h.norm.eventually_le_const (by linarith)⟩

theorem bounded_of_error (h : Tendsto b l (𝓝 z)) (t : Tendsto r l (𝓝 0))
    (e : ∀ᶠ y in l, ‖b y-a y‖ ≤ r y*‖a y‖) :
    ∃ M : ℝ, ∀ᶠ y in l, ‖a y‖ ≤ M := by
  obtain ⟨M,w⟩ := bounded_of_limit h
  refine ⟨2*M,?_⟩
  filter_upwards [w,t.eventually_le_const (by norm_num : (0:ℝ) < 1/2),e] with y j k v
  have d := norm_sub_norm_le (a y) (b y)
  rw [norm_sub_rev] at d
  linarith only [d,j,v,mul_le_mul_of_nonneg_right k (norm_nonneg (a y))]

theorem same_limit (t : Tendsto r l (𝓝 0))
    (e : ∀ᶠ y in l, ‖b y-a y‖ ≤ r y) :
    Tendsto a l (𝓝 z) ↔ Tendsto b l (𝓝 z) := by
  have u : Tendsto (fun y => b y-a y) l (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (.of_forall fun _ => norm_nonneg _) e t)
  constructor
  · intro h
    simpa only [sub_add_cancel,zero_add] using u.add h
  intro h
  simpa only [sub_sub_cancel,sub_zero] using h.sub u

theorem reference_limits {α : Type} {a b : Y → α → ℂ} {F : α → ℂ} {p : α → ℝ}
    (x₀ : α) (t : Tendsto r l (𝓝 0)) (u : ∀ᶠ y in l, 0 ≤ r y) (w : ∀ x, 0 ≤ p x)
    (e : ∀ᶠ y in l, ∀ x, ‖b y x - a y x‖ ≤ r y * (p x * ‖a y x₀‖)) :
    (∀ x, Tendsto (fun y => a y x) l (𝓝 (F x))) ↔
      ∀ x, Tendsto (fun y => b y x) l (𝓝 (F x)) := by
  have both : (∃ M : ℝ, ∀ᶠ y in l, ‖a y x₀‖ ≤ M) →
      ∀ x, Tendsto (fun y => a y x) l (𝓝 (F x)) ↔
        Tendsto (fun y => b y x) l (𝓝 (F x)) := by
    rintro ⟨M,h⟩ x
    apply same_limit (r:=fun y => r y*(p x*M)) (by simpa using t.mul_const (p x*M))
    filter_upwards [h,e,u] with y m v l₀
    exact (v x).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left m (w x)) l₀)
  constructor
  · exact fun h x => (both (bounded_of_limit (h x₀)) x).mp (h x)
  intro h x
  apply (both _ x).mpr (h x)
  apply bounded_of_error (h x₀) (r:=fun y => r y*p x₀) (by simpa using t.mul_const (p x₀))
  exact e.mono fun _ v => by simpa only [mul_assoc] using v x₀

end ExactContacts.Sampling
