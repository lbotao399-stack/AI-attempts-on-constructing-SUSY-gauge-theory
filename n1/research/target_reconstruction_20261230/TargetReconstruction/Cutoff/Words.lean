import TargetReconstruction.Cutoff.Slot

/-! Replacement of moving tests in ordered cutoff words, one slot at a time. -/

namespace TargetReconstruction
open Filter Paper
open scoped Topology SchwartzMap
noncomputable section

namespace CutoffProof

lemma factor_update {A : Type} [Monoid A] {k : ℕ} (p : Fin k → Test → A)
    (h : Fin k → Test) (j : Fin k) :
    ∃ x y : A, ∀ φ : Test,
      (List.ofFn fun i => p i (Function.update h j φ i)).prod = x * p j φ * y := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    cases j using Fin.cases with
    | zero =>
      refine ⟨1, (List.ofFn fun i : Fin k => p i.succ (h i.succ)).prod, fun φ => ?_⟩
      simp [List.ofFn_succ, Function.update_of_ne]
    | succ j =>
      obtain ⟨x, y, hxy⟩ := ih (fun i => p i.succ) (fun i => h i.succ) j
      refine ⟨p 0 (h 0) * x, y, fun φ => ?_⟩
      simpa [List.ofFn_succ, Function.update_apply, (Fin.succ_ne_zero j).symm, mul_assoc] using
        congrArg (p 0 (h 0) * ·) (hxy φ)

lemma value_update {V : Type} [AddCommGroup V] [Module ℂ V] (F : Cutoffs V)
    (hc : ∀ n v x y, Continuous fun f : Test => F.E n (x * F.Φ n v f * y))
    {k : ℕ} (v : Fin k → V) (n : ℕ) (h : Fin k → Test) (j : Fin k) :
    ∃ T : Test →L[ℂ] ℂ, ∀ φ,
      T φ = F.value n (List.ofFn fun i => (v i, Function.update h j φ i)) := by
  obtain ⟨x, y, hxy⟩ := factor_update (fun i => ⇑(F.Φ n (v i))) h j
  let T : Test →L[ℂ] ℂ :=
    { toFun := fun φ => F.E n (x * F.Φ n (v j) φ * y)
      map_add' := by intros; simp [mul_add, add_mul]
      map_smul' := by intros; simp
      cont := hc n (v j) x y }
  refine ⟨T, fun φ => ?_⟩
  simp only [Cutoffs.value, List.map_ofFn, Function.comp_def]
  rw [hxy φ]
  rfl

end CutoffProof
open CutoffProof

theorem wordsNode : WordsNode := by
  intro V _ _ F hc k v K hK hlim g f hg hf hgf
  let W (n : ℕ) (h : Fin k → Test) := F.value n (List.ofFn fun i => (v i, h i))
  have move (s : Finset (Fin k)) (h : Fin k → Test) (hh : ∀ i, tsupport (h i) ⊆ K i) :
      Tendsto (fun n => W n (s.piecewise (g n) h) - W n (s.piecewise f h)) atTop (𝓝 0) := by
    induction s using Finset.induction_on generalizing h with
    | empty => simp
    | @insert j s hj ih =>
      have hu (φ : Test) (hφ : tsupport φ ⊆ K j) :
          ∀ i, tsupport (Function.update h j φ i) ⊆ K i := by
        intro i
        by_cases hi : i = j
        · subst i
          simpa using hφ
        · simpa [hi] using hh i
      choose T hT using fun n => value_update F hc v n (s.piecewise (g n) h) j
      have he (n : ℕ) (φ : Test) :
          T n φ = W n (s.piecewise (g n) (Function.update h j φ)) := by
        rw [hT, Finset.update_piecewise_of_notMem _ _ _ hj]
      have hpoint (φ : Test) (hφ : tsupport φ ⊆ K j) :
          ∃ z, Tendsto (fun n => T n φ) atTop (𝓝 z) := by
        have hs (i : Fin k) :
            tsupport (s.piecewise f (Function.update h j φ) i) ⊆ K i :=
          s.piecewise_cases f (Function.update h j φ) (i := i)
            (fun t : Test => tsupport t ⊆ K i) (hf i) (hu φ hφ i)
        obtain ⟨z, hz⟩ := hlim _ hs
        refine ⟨z, ?_⟩
        simpa only [he, W, sub_add_cancel, zero_add] using (ih _ (hu φ hφ)).add hz
      have hjlim := slotNode _ (hK j) T hpoint (fun n => g n j) (f j)
        (hg.mono fun _ hn => hn j) (hf j) (hgf j)
      simpa only [Finset.piecewise_insert, Finset.update_piecewise_of_notMem _ _ _ hj,
        he, sub_add_sub_cancel, zero_add] using hjlim.add (ih _ (hu _ (hf j)))
  simpa only [Finset.piecewise_univ, W] using move Finset.univ f hf

end
end TargetReconstruction
