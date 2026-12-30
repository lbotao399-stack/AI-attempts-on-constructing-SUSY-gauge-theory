import Recon.Proof.WordForm

/-! # The node `WordsDense`

Each test function is a limit of compactly supported ones (`exists_cut`). A word is a multilinear function of its test functions, bounded by
a product of seminorms (`wordForm`), so it is continuous (`multi_tendsto`): each word lies in the closure of the words with compactly
supported test functions. -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology GoT.LineDeriv
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors

namespace Recon.StDense

/-- A multilinear map that is bounded by the product of one continuous seminorm is continuous along sequences. -/
theorem multi_tendsto {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}
    (J : MultilinearMap ℂ (fun _ : Fin n => Test) H) {C : ℝ} {S : Finset (ℕ × ℕ)}
    (b : ∀ h, ‖J h‖ ≤ C * ∏ i, S.sup (schwartzSeminormFamily ℂ E4 ℂ) (h i))
    (h : Fin n → Test) (u : ℕ → Fin n → Test)
    (hu : ∀ i, Tendsto (fun k => u k i) atTop (𝓝 (h i))) : Tendsto (fun k => J (u k)) atTop (𝓝 (J h)) := by
  classical
  have e (k : ℕ) : J (u k) = J h + ∑ s ∈ Finset.univ.erase Finset.univ, J (s.piecewise h (u k - h)) := by
    rw [← congrArg J (add_sub_cancel h (u k)), J.map_add_univ,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ Finset.univ), Finset.piecewise_univ]
  have z (s : Finset (Fin n)) (hs : s ∈ Finset.univ.erase Finset.univ) : Tendsto (fun k => J (s.piecewise h (u k - h))) atTop (𝓝 0) := by
    obtain ⟨i, hi⟩ : ∃ i, i ∉ s := by
      by_contra q; push_neg at q
      exact Finset.ne_of_mem_erase hs (Finset.eq_univ_iff_forall.2 q)
    have f (i : Fin n) : Tendsto (fun k => S.sup (schwartzSeminormFamily ℂ E4 ℂ) (s.piecewise h (u k - h) i)) atTop
        (𝓝 (S.sup (schwartzSeminormFamily ℂ E4 ℂ) (s.piecewise h 0 i))) := by
      refine ((sup_continuous S).tendsto _).comp ?_
      by_cases q : i ∈ s
      · simpa [Finset.piecewise, q] using tendsto_const_nhds
      · simpa [Finset.piecewise, q] using (hu i).sub_const (h i)
    have p := (tendsto_finset_prod Finset.univ fun i _ => f i).const_mul C
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Finset.piecewise, hi]), mul_zero] at p
    exact squeeze_zero_norm (fun k => b _) p
  simp only [e]
  simpa using (tendsto_finset_sum _ z).const_add (J h)

end Recon.StDense

namespace Recon
open StDense

/-- **The node `WordsDense`.** -/
theorem wordsDense : WordsDense := by
  intro T K m ν reg H _ _ _ U j hj
  let r : Combo T →ₗ[ℂ] H := U.smooth.subtype ∘ₗ j
  have hr : Reads ν r := by
    refine ⟨hj.total.mono ?_, hj.inner⟩
    rintro _ ⟨_, ⟨X, rfl⟩, rfl⟩
    exact ⟨X, rfl⟩
  let D : Submodule ℂ H := ((cpt T).map r).topologicalClosure
  have w (l : List (T.L × Test)) : r (Finsupp.single l 1) ∈ D := by
    obtain ⟨J, C, S, -, hJ, b⟩ := wordForm reg hr fun i => (l.get i).1
    choose u cu _ tu using fun i => exists_cut (l.get i).2
    have t := multi_tendsto J b (fun i => (l.get i).2) (fun k i => u i k) tu
    rw [hJ, show (List.ofFn fun i => ((l.get i).1, (l.get i).2)) = l from List.ofFn_get l] at t
    refine mem_closure_of_tendsto t (Eventually.of_forall fun k => ?_)
    rw [hJ]
    refine ⟨_, Finsupp.single_mem_supported ℂ _ fun p hp => ?_, rfl⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
    exact cu i k
  have all (X : Combo T) : r X ∈ D := by
    induction X using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact D.zero_mem
    | add X Y a b => rw [map_add]; exact D.add_mem a b
    | single l c =>
      rw [show Finsupp.single l c = c • Finsupp.single l (1 : ℂ) by simp, map_smul]
      exact D.smul_mem c (w l)
  have d : Dense ((cpt T).map r : Set H) := by
    refine dense_closure.1 (hr.1.mono ?_)
    rintro _ ⟨X, rfl⟩
    exact all X
  refine d.mono ?_
  rintro _ ⟨X, hX, rfl⟩
  exact ⟨j X, ⟨X, hX, rfl⟩, rfl⟩

example : WordsDense := wordsDense

end Recon
