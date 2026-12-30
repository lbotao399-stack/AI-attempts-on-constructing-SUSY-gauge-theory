import XuGap.CommonDiagonal
import XuGap.CommonSamples

/-!
# Extend convergence one variable at a time

Each approximation uses the actual seminorm and the other fixed
arguments. There is no uniform choice of seminorm, scale, start, or
approximation rate across periods, arities or label tuples.
-/

noncomputable section
open Filter Topology Function
namespace XuGap.CommonOS

abbrev Region (k : ℕ) := Fin k → Set Point
abbrev Tests (k : ℕ) := Fin k → Probe

variable {k : ℕ} (K : Region k)

def Fits (f : Tests k) : Prop := ∀ i, tsupport (f i) ⊆ K i

theorem Fits.replace {K : Region k} {f : Tests k} (h : Fits K f) (i : Fin k)
    {g : Probe} (hg : tsupport g ⊆ K i) : Fits K (update f i g) := by
  intro j
  by_cases hj : j = i
  · subst j
    rw [update_self]
    exact hg
  · rw [update_of_ne hj]
    exact h j

def SubSlot (F : Tests k → ℂ) : Prop :=
  ∀ (f : Tests k), Fits K f → ∀ i, ∀ g : Probe, tsupport g ⊆ K i →
    F f - F (update f i g) = F (update f i (f i - g))

def Control (F : ℕ → Tests k → ℂ) : Prop :=
  ∃ (C : ℝ) (s : Orders), ∀ᶠ n in atTop, ∀ f, Fits K f →
    ‖F n f‖ ≤ C * ∏ j, size s (f j)

theorem one_slot (F : ℕ → Tests k → ℂ) (hb : Control K F)
    (hs : ∀ᶠ n in atTop, SubSlot K (F n))
    {f : Tests k} (hf : Fits K f) {i : Fin k} {u : ℕ → Probe}
    (hu : DenseInside (K i) u)
    (ht : ∀ l, Settles (fun n => F n (update f i (u l)))) :
    Settles (fun n => F n f) := by
  obtain ⟨C,s,h⟩ := hb
  let P := C * ∏ j ∈ Finset.univ.erase i, size s (f j)
  apply settles_of_close
  intro ε hε
  have hp : 0 < |P| + 1 := by positivity
  obtain ⟨l,hl⟩ := hu.2 (f i) (hf i) s (ε / (|P|+1)) (div_pos hε hp)
  refine ⟨_,ht l,?_⟩
  filter_upwards [h,hs] with n hn hs'
  rw [hs' f hf i (u l) (hu.1 l)]
  refine lt_of_le_of_lt (hn _ (hf.replace i (sub_support (hf i) (hu.1 l)))) ?_
  have he : (∏ j ∈ Finset.univ.erase i, size s (update f i (f i-u l) j)) =
      ∏ j ∈ Finset.univ.erase i, size s (f j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [update_of_ne (Finset.mem_erase.mp hj).1]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),he,update_self,← mul_assoc]
  have hh := (lt_div_iff₀ hp).mp hl
  rw [mul_comm] at hh
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    ((le_abs_self P).trans (le_add_of_nonneg_right zero_le_one))
    (apply_nonneg (size s) _)) hh

theorem all_slots (F : ℕ → Tests k → ℂ) (hb : Control K F)
    (hs : ∀ᶠ n in atTop, SubSlot K (F n))
    (u : Fin k → ℕ → Probe) (hu : ∀ i, DenseInside (K i) (u i))
    (ht : ∀ a : Fin k → ℕ, Settles (fun n => F n (fun i => u i (a i)))) :
    ∀ f, Fits K f → Settles (fun n => F n f) := by
  classical
  suffices h : ∀ S : Finset (Fin k), ∀ f, Fits K f →
      (∀ i ∉ S, f i ∈ Set.range (u i)) → Settles (fun n => F n f) by
    exact fun f hf => h Finset.univ f hf (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro f _ h
    choose a ha using fun i => h i (by simp)
    have he : (fun i => u i (a i)) = f := funext ha
    simpa only [he] using ht a
  | @insert i S hi ih =>
    intro f hf h
    apply one_slot K F hb hs hf (hu i)
    intro l
    apply ih _ (hf.replace i ((hu i).1 l))
    intro j hj
    by_cases he : j = i
    · subst j
      rw [update_self]
      exact Set.mem_range_self _
    · rw [update_of_ne he]
      exact h j (by simp [he,hj])

#print axioms XuGap.CommonOS.Region
#print axioms XuGap.CommonOS.Tests
#print axioms XuGap.CommonOS.Fits
#print axioms XuGap.CommonOS.Fits.replace
#print axioms XuGap.CommonOS.SubSlot
#print axioms XuGap.CommonOS.Control
#print axioms XuGap.CommonOS.one_slot
#print axioms XuGap.CommonOS.all_slots

end XuGap.CommonOS
