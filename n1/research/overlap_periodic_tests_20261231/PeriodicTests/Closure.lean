import FixedWords.Windows

/-! Passing to closure at one fixed outer index. Only the inner tail needs a common bound. -/

noncomputable section
open Filter Topology Function GoT LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.Split LatticeDag.ChargeWitness
namespace PeriodicTests

open Set

variable {k : ℕ} (D : Fin k → Submodule ℂ Test)

abbrev BoxSpace := ∀ j, D j

def unpack (f : BoxSpace D) (j : Fin k) : Test := f j

def corner (x y : BoxSpace D) (s : Finset (Fin k)) : Fin k → Test :=
  s.piecewise (unpack D x - unpack D y) (unpack D y)

theorem expand (L : MultilinearMap ℂ (fun _ : Fin k => Test) ℂ) (x y : BoxSpace D) :
    L (unpack D x) = (∑ s ∈ Finset.univ.erase (∅ : Finset (Fin k)), L (corner D x y s)) + L (unpack D y) := by
  have e : corner D x y ∅ = unpack D y := by ext j : 1; simp [corner]
  have h := L.map_add_univ (unpack D x - unpack D y) (unpack D y)
  rw [sub_add_cancel] at h
  rw [h, ← e] -- move the empty set to the last summand
  exact (Finset.sum_erase_add _ (fun s => L (corner D x y s)) (Finset.mem_univ ∅)).symm

variable (p : Seminorm ℂ Test) (C : ℝ)

def loss (x y : BoxSpace D) : ℝ :=
  ∑ s ∈ Finset.univ.erase (∅ : Finset (Fin k)), C * ∏ j, p (corner D x y s j)

theorem loss_zero (x : BoxSpace D) : loss D p C x x = 0 := by
  refine Finset.sum_eq_zero fun s hs => ?_
  obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hs)
  rw [Finset.prod_eq_zero (Finset.mem_univ j) (show p (corner D x x s j) = 0 by simp [corner, hj]), mul_zero]

theorem loss_continuous (hp : Continuous p) (x : BoxSpace D) : Continuous (loss D p C x) := by
  apply continuous_finset_sum
  intro s _
  apply continuous_const.mul
  apply continuous_finset_prod
  intro j _
  apply hp.comp
  have u : Continuous fun y : BoxSpace D => unpack D y j :=
    continuous_subtype_val.comp (continuous_apply _)
  by_cases h : j ∈ s
  · simpa [corner, h] using (continuous_const (y := unpack D x j)).sub u
  · simpa [corner, h] using u

theorem closure_bound (hp : Continuous p) (Λ : ℕ → MultilinearMap ℂ (fun _ : Fin k => Test) ℂ)
    (hb : ∀ᶠ N in atTop, ∀ f, (∀ j, f j ∈ D j) → ‖Λ N f‖ ≤ C * ∏ j, p (f j))
    {S : Set (BoxSpace D)} {M : ℝ} (h : ∀ y ∈ S, ∀ᶠ N in atTop, ‖Λ N (unpack D y)‖ ≤ M)
    {x} (hx : x ∈ closure S) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ‖Λ N (unpack D x)‖ ≤ M + ε := by
  have near : ∀ᶠ y in 𝓝 x, loss D p C x y < ε :=
    ((loss_continuous D p C hp x).tendsto x).eventually_lt_const (by rwa [loss_zero])
  obtain ⟨y, hy, hs⟩ := mem_closure_iff_nhds.mp hx _ near
  filter_upwards [hb, h y hs] with N hN hyN
  rw [expand D (Λ N) x y, add_comm M ε]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans ?_) hyN)
  refine le_trans ?_ (show loss D p C x y < ε from hy).le
  refine Finset.sum_le_sum fun s _ => hN _ fun j => ?_
  by_cases hjs : j ∈ s
  · simpa [corner, hjs, unpack] using (D j).sub_mem (x j).2 (y j).2
  · simp [corner, hjs, unpack]

end PeriodicTests

#print axioms PeriodicTests.expand
#print axioms PeriodicTests.loss_zero
#print axioms PeriodicTests.loss_continuous
#print axioms PeriodicTests.closure_bound
