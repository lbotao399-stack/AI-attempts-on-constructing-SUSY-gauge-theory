import PairedWords.Fixed

/-! Multilinear expansion controls small changes in all the profiles at once. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT LatticeGap
open scoped ContDiff
open LatticeDag.ChargeWitness
variable {k : ℕ}
variable {D : Fin k → Submodule ℂ Test}
variable {L : ℕ → Forms k}

theorem vanish_one (h : CommonControl D L) (g : ℕ → Fin k → Test) (u : Fin k → Test)
    (hg : ∀ᶠ N in atTop, ∀ j, g N j ∈ D j)
    (t : ∀ j, Tendsto (fun N => g N j) atTop (𝓝 (u j))) (a : Fin k) (ha : u a = 0) :
    Tendsto (fun N => L N (g N)) atTop (𝓝 0) := by
  obtain ⟨p,C,hp,b⟩ := h
  have e : (∏ j, p (u j)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ a) (by rw [ha,map_zero])
  have hm := (tendsto_finset_prod Finset.univ
    (fun j _ => (hp.tendsto (u j)).comp (t j))).const_mul C
  rw [e,mul_zero] at hm
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hm
  filter_upwards [hg,b] with N aN bN using bN (g N) aN

theorem perturb_sum (T : Forms k) (f g : Fin k → Test) :
    T g - T f = ∑ s ∈ (Finset.univ : Finset (Finset (Fin k))).erase ∅,
      T (s.piecewise (g - f) f) := by
  have h := T.map_add_univ (g-f) f
  rw [sub_add_cancel,← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)] at h
  rw [h]
  simp

theorem perturb (h : CommonControl D L) (g : ℕ → Fin k → Test) (f : Fin k → Test)
    (hf : ∀ j, f j ∈ D j) (hg : ∀ᶠ N in atTop, ∀ j, g N j ∈ D j)
    (t : ∀ j, Tendsto (fun N => g N j) atTop (𝓝 (f j))) :
    Tendsto (fun N => L N (g N) - L N f) atTop (𝓝 0) := by
  simp_rw [perturb_sum]
  have hm (s : Finset (Fin k)) (hs : s ∈ Finset.univ.erase ∅) :
      Tendsto (fun N => L N (s.piecewise (g N - f) f)) atTop (𝓝 0) := by
    obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hs).1
    refine vanish_one h _ (s.piecewise 0 f) ?_ ?_ a (by simp [ha])
    · filter_upwards [hg] with N hN j
      by_cases e : j ∈ s
      · simpa [e] using (D j).sub_mem (hN j) (hf j)
      · simpa [e] using hf j
    · intro j
      by_cases e : j ∈ s
      · simpa [e] using (t j).sub (tendsto_const_nhds (x := f j))
      · simpa [e] using (tendsto_const_nhds (x := f j) (f := atTop (α := ℕ)))
  simpa using tendsto_finset_sum _ hm

#print axioms PairedWords.vanish_one
#print axioms PairedWords.perturb_sum
#print axioms PairedWords.perturb

end PairedWords
end
