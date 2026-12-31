import TargetReconstruction.Periodic.WordNNice

namespace TargetReconstruction.Periodic
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction
open scoped Topology ContDiff SchwartzMap ComplexConjugate
noncomputable section
namespace WordN


variable {ℓ δ ε : ℝ} {n m : Index} {x y : Space}

theorem gap_lt (hl : 0 < ℓ) (hx : x ∈ Cell ℓ δ n) (hy : y ∈ Cell ℓ ε m)
    {j : Fin 4} (hj : n j < m j) : δ + ε ≤ ‖x-y‖ := by
  refine le_trans ?_ (PiLp.norm_apply_le (x-y) j)
  rw [PiLp.sub_apply,Real.norm_eq_abs,le_abs]
  right
  have ht : (n j : ℝ) + 1 ≤ m j := by exact_mod_cast (show n j + 1 ≤ m j by omega)
  linarith [(hx j).2, (hy j).1, mul_le_mul_of_nonneg_left ht hl.le]

theorem gap (hl : 0 < ℓ) (hx : x ∈ Cell ℓ δ n) (hy : y ∈ Cell ℓ ε m)
    (hne : n ≠ m) : δ + ε ≤ ‖x-y‖ := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  rcases lt_or_gt_of_ne hj with h|h
  · exact gap_lt hl hx hy h
  · rw [add_comm,norm_sub_rev]; exact gap_lt hl hy hx h

/-- A nonempty support determines its cell. -/
def locate (ℓ : ℝ) (f : Test) : Index := by
  classical
  exact if h : ∃ n ε, 0 < ε ∧ tsupport f ⊆ Cell ℓ ε n then h.choose else 0

theorem locate_eq (hl : 0 < ℓ) (hd : 0 < δ) {f : Test}
    (hf : tsupport f ⊆ Cell ℓ δ n) (hne : (tsupport f).Nonempty) : locate ℓ f = n := by
  have h : ∃ m ε, 0 < ε ∧ tsupport f ⊆ Cell ℓ ε m := ⟨n,δ,hd,hf⟩
  rw [locate, dif_pos h]
  obtain ⟨ε,hε,hs⟩ := h.choose_spec
  obtain ⟨x,hx⟩ := hne
  by_contra hn
  have hg := gap hl (hs hx) (hf hx) hn
  rw [sub_self,norm_zero] at hg
  linarith

theorem lower {α : Type} (f : α → ℝ) (w : List α) (h : ∀ a ∈ w, 0 < f a) :
    ∃ δ > 0, ∀ a ∈ w, δ ≤ f a := by
  induction w with
  | nil => exact ⟨1,one_pos,by simp⟩
  | cons e w ih =>
    simp only [List.forall_mem_cons] at h ⊢
    obtain ⟨δ,hδ,ht⟩ := ih h.2
    exact ⟨min (f e) δ, lt_min h.1 hδ, min_le_left _ _, fun a ha => (min_le_right _ _).trans (ht a ha)⟩

def Range (H : ℕ) (n : Index) := ∀ j, -(H:ℤ) ≤ n j ∧ n j < H

theorem eventually_range {d : ℕ → ℝ} (hd : Tendsto d atTop atTop) (hl : 0 < ℓ)
    (n : Index) : ∀ᶠ i in atTop, ∀ H : ℕ, d i = 2 * H * ℓ → Range H n := by
  have hj (j : Fin 4) : ∀ᶠ i in atTop, ∀ H : ℕ, d i = 2 * H * ℓ →
      -(H:ℤ) ≤ n j ∧ n j < H := by
    filter_upwards [hd.eventually (eventually_gt_atTop (2 * |(n j : ℝ)| * ℓ))] with i hi H he
    rw [he] at hi
    have ht : |(n j : ℝ)| < H := by nlinarith
    exact_mod_cast (show -(H:ℝ) ≤ n j ∧ (n j : ℝ) < H from
      ⟨(abs_lt.mp ht).1.le,(abs_lt.mp ht).2⟩)
  filter_upwards [eventually_all.mpr hj] with i hi H he j using hi j H he

variable {V : Type} {κ : Index → Kind V} {c : V × Test → Index} {w : Word V}

theorem nice_cells (hl : 0 < ℓ) (hw : InCells ℓ κ c w) {H : ℕ}
    (hr : ∀ e ∈ w, Range H (c e)) :
    ∃ δ > 0, Nice (2 * H * ℓ) δ w := by
  obtain ⟨δ,hδ,hb⟩ := lower (fun e => (κ (c e)).ε) w (fun e he => (hw.pos e he).1)
  refine ⟨δ,hδ,?_,hw.sep.imp_of_mem ?_⟩
  · intro e he x hx j
    obtain ⟨h1,h2⟩ := hr e he j
    have h3 : -(H:ℝ) ≤ c e j := by exact_mod_cast h1
    have h4 : (c e j : ℝ) + 1 ≤ H := by exact_mod_cast (show c e j + 1 ≤ (H:ℤ) by omega)
    obtain ⟨h5,h6⟩ := hw.supp e he hx j
    refine abs_le.mpr ⟨?_,?_⟩ <;>
      linarith [hb e he, mul_le_mul_of_nonneg_left h3 hl.le, mul_le_mul_of_nonneg_left h4 hl.le]
  · intro e f he hf hs x hx y hy
    by_cases heq : c e = c f
    · exact (hb e he).trans (hs heq x hx y hy)
    exact le_trans (by linarith [hb e he, hb f hf]) (gap hl (hw.supp e he hx) (hw.supp f hf hy) heq)

theorem pairs {α β : Type} {R : α → β → Prop} {w : List α} {a : List β} (h : List.Forall₂ R w a) :
    ∃ l : List (α × β), w = l.map Prod.fst ∧ a = l.map Prod.snd ∧ ∀ e ∈ l, R e.1 e.2 := by
  induction h with
  | nil => exact ⟨[],rfl,rfl,by simp⟩
  | @cons x y _ _ h _ ih =>
    obtain ⟨l,rfl,rfl,hl⟩ := ih
    exact ⟨(x,y)::l,rfl,rfl,List.forall_mem_cons.mpr ⟨h,hl⟩⟩

end WordN
end
end TargetReconstruction.Periodic
