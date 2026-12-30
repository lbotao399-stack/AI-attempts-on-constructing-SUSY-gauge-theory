import XuGap.CommonScheme

/-! Extend convergence when the cutoff threshold depends on the tests. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function XuGap.CommonOS
variable {k : ℕ} {K : Region k} {F : ℕ → Tests k → ℂ}

/-- The quantifier order supplied by PeriodicBound after fixing a period. -/
def TestBound (K : Region k) (F : ℕ → Tests k → ℂ) : Prop :=
  ∃ (C : ℝ) (s : Orders), ∀ f, Fits K f → ∀ᶠ n in atTop,
    ‖F n f‖ ≤ C * ∏ j, size s (f j)

theorem TestBound.along (hb : TestBound K F) {c : ℕ → ℕ} (hc : StrictMono c) :
    TestBound K (fun n => F (c n)) := by
  obtain ⟨C,s,h⟩ := hb
  exact ⟨C,s,fun f hf => hc.tendsto_atTop.eventually (h f hf)⟩

/-- Adapt the telescoping argument of CommonExtend.one_slot. Only the
single chosen difference needs an eventual bound for this tolerance. -/
theorem approximate_slot (hb : TestBound K F)
    (hs : ∀ᶠ n in atTop, SubSlot K (F n))
    {f : Tests k} (hf : Fits K f) {i : Fin k} {u : ℕ → XuGap.CommonOS.Probe}
    (hu : DenseInside (K i) u)
    (ht : ∀ l, Settles (fun n => F n (update f i (u l)))) :
    Settles (fun n => F n f) := by
  obtain ⟨C,s,h⟩ := hb
  let M := C * ∏ j ∈ Finset.univ.erase i, size s (f j)
  refine settles_of_close fun ε hε => ?_
  have hp : 0 < |M| + 1 := by positivity
  obtain ⟨l,hl⟩ := hu.2 (f i) (hf i) s (ε / (|M|+1)) (div_pos hε hp)
  have hd := hf.replace i (sub_support (hf i) (hu.1 l))
  refine ⟨_,ht l,?_⟩
  filter_upwards [h _ hd, hs] with n hn hs'
  rw [hs' f hf i (u l) (hu.1 l)]
  refine hn.trans_lt ?_
  have he : (∏ j ∈ Finset.univ.erase i, size s (update f i (f i-u l) j)) =
      ∏ j ∈ Finset.univ.erase i, size s (f j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [update_of_ne (Finset.mem_erase.mp hj).1]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), he, update_self, ← mul_assoc]
  have hh := (lt_div_iff₀ hp).mp hl
  rw [mul_comm] at hh
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))
    (apply_nonneg (size s) _)) hh

theorem all_arguments (hb : TestBound K F) (hs : ∀ᶠ n in atTop, SubSlot K (F n))
    {u : Fin k → ℕ → XuGap.CommonOS.Probe} (hu : ∀ i, DenseInside (K i) (u i))
    (ht : ∀ a : Fin k → ℕ, Settles (fun n => F n (fun i => u i (a i)))) :
    ∀ f, Fits K f → Settles (fun n => F n f) := by
  classical
  have key (S : Finset (Fin k)) : ∀ f, Fits K f →
      (∀ i ∉ S, f i ∈ Set.range (u i)) → Settles (fun n => F n f) := by
    induction S using Finset.induction_on with
    | empty =>
      intro f _ h
      choose a ha using fun i => h i (by simp)
      have he : (fun i => u i (a i)) = f := funext ha
      simpa only [he] using ht a
    | @insert i S hi ih =>
      intro f hf h
      apply approximate_slot hb hs hf (hu i)
      intro l
      refine ih _ (hf.replace i ((hu i).1 l)) ?_
      intro j hj
      by_cases he : j = i
      · subst j
        rw [update_self]
        exact Set.mem_range_self _
      · rw [update_of_ne he]
        exact h j (by simp [he,hj])
  exact fun f hf => key Finset.univ f hf (by simp)

#print axioms MassLift.TestBound
#print axioms MassLift.TestBound.along
#print axioms MassLift.approximate_slot
#print axioms MassLift.all_arguments

end MassLift
end
