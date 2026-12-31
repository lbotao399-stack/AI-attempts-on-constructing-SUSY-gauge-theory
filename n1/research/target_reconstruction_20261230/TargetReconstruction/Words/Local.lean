import TargetReconstruction.Words.Nodes

/-!
# Local smooth kernels for words
Multiplication by smooth cutoffs gives a multilinear map on all test
functions. On smaller balls this leaves every test and its derivatives
unchanged, so the decay and reconstruction estimates apply.
-/

namespace TargetReconstruction.Words
open Paper TargetReconstruction.Periodic
open scoped ContDiff
noncomputable section

namespace Local

variable {V : Type} {k : ℕ} {ρ : ℝ} {y : Fin k → Space}

private lemma cutoff (z : Space) (hρ : 0 < ρ) :
    ∃ T : Test →ₗ[ℂ] Test, (∀ f, tsupport (T f) ⊆ Metric.closedBall z ρ) ∧
      ∀ f : Test, tsupport f ⊆ Metric.closedBall z (ρ/2) → T f = f := by
  let b : ContDiffBump z := ⟨ρ/2, ρ, by positivity, by linarith⟩
  let F (f : Test) (x : Space) := (b x : ℂ) * f x
  have hs (f : Test) : tsupport (F f) ⊆ Metric.closedBall z ρ := by
    refine closure_minimal ?_ Metric.isClosed_closedBall
    intro x hx
    have hb : b x ≠ 0 := fun he => hx (by simp [F, he])
    exact b.tsupport_eq ▸ (subset_tsupport b hb)
  have hc (f : Test) : HasCompactSupport (F f) :=
    (isCompact_closedBall z ρ).of_isClosed_subset (isClosed_tsupport _) (hs f)
  have hd (f : Test) : ContDiff ℝ ∞ (F f) :=
    (Complex.ofRealCLM.contDiff.comp b.contDiff).mul (f.smooth ⊤)
  let T : Test →ₗ[ℂ] Test :=
    { toFun := fun f => (hc f).toSchwartzMap (hd f)
      map_add' := by
        intro f g
        ext1 x
        change F (f + g) x = F f x + F g x
        simp [F, mul_add]
      map_smul' := by
        intro c f
        ext1 x
        change F (c • f) x = c * F f x
        simp [F, mul_left_comm] }
  refine ⟨T, hs, fun f hf => ?_⟩
  ext1 x
  change F f x = f x
  by_cases hx : f x = 0
  · simp [F, hx]
  · simp [F, b.one_of_mem_closedBall (hf (subset_tsupport _ hx))]

private lemma disjoined (v : Fin k → V)
    (hsep : ∀ i j, i ≠ j → Disjoint (Metric.closedBall (y i) ρ) (Metric.closedBall (y j) ρ))
    {g : Fin k → Test} (hg : Near y ρ g) : Disjoined (word v g) := by
  constructor
  · intro e he
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
    exact (isCompact_closedBall (y i) ρ).of_isClosed_subset (isClosed_tsupport _) (hg i)
  · exact List.pairwise_ofFn.mpr fun i j hij => (hsep i j hij.ne).mono (hg i) (hg j)

private lemma split_word (v : Fin k → V) (T : Fin k → Test →ₗ[ℂ] Test)
    (g : Fin k → Test) (i : Fin k) :
    ∃ u u' : Word V, ∀ f : Test,
      word v (fun j => T j (Function.update g i f j)) = u ++ (v i, T i f) :: u' := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero =>
      refine ⟨[], word (fun j : Fin k => v j.succ) (fun j => T j.succ (g j.succ)), fun f => ?_⟩
      simp [word, List.ofFn_succ]
    | succ i =>
      obtain ⟨u, u', hu⟩ := ih (fun j => v j.succ) (fun j => T j.succ) (fun j => g j.succ) i
      refine ⟨(v 0, T 0 (g 0)) :: u, u', fun f => ?_⟩
      have he : (fun j : Fin k => Function.update g i.succ f j.succ) =
          Function.update (fun j : Fin k => g j.succ) i f := by
        funext j
        by_cases h : j = i <;> simp [h]
      unfold word
      simp only [List.ofFn_succ, List.cons_append, Function.update_of_ne (Fin.succ_ne_zero i).symm]
      congr 1
      simpa only [word, ← he] using hu f

variable [AddCommGroup V] [Module ℂ V] {W : Word V → ℂ}

private lemma multilinear (hW : SmearedLaws W) (v : Fin k → V)
    (hsep : ∀ i j, i ≠ j → Disjoint (Metric.closedBall (y i) ρ) (Metric.closedBall (y j) ρ))
    (T : Fin k → Test →ₗ[ℂ] Test) (hT : ∀ j f, tsupport (T j f) ⊆ Metric.closedBall (y j) ρ) :
    ∃ L : MultilinearMap ℂ (fun _ : Fin k => Test) ℂ,
      ∀ g, L g = W (word v fun j => T j (g j)) := by
  let F (g : Fin k → Test) := W (word v fun j => T j (g j))
  have lin : ∀ [DecidableEq (Fin k)] (g : Fin k → Test) (i : Fin k) (c : ℂ) (f f' : Test),
      F (Function.update g i (c • f + f')) =
        c * F (Function.update g i f) + F (Function.update g i f') := by
    let d : DecidableEq (Fin k) := inferInstance
    intro inst g i c f f'
    cases Subsingleton.elim d inst
    obtain ⟨u, u', hu⟩ := split_word v T g i
    have hd (a : Test) : Disjoined (u ++ (v i, T i a) :: u') := by
      rw [← hu a]
      exact disjoined v hsep (fun j => hT j _)
    unfold F
    rw [hu, hu, hu, map_add, map_smul]
    exact hW.linear_test u u' c (v i) _ _ (hd f) (hd f')
  refine ⟨⟨F, ?_, ?_⟩, fun _ => rfl⟩
  · intro inst g i f f'
    simpa using lin g i 1 f f'
  · intro inst g i c f
    have e := lin g i 1 0 0
    have h0 : F (Function.update g i 0) = 0 := by
      simpa using e
    simpa [h0] using lin g i c f 0

private lemma transfer {r : ℕ} {F G : (Fin k → Test) → ℂ} (hρ : 0 < ρ)
    (hF : FreeDerivatives y ρ r F)
    (hG : ∀ g, Near y (ρ/2) g → G g = F g) : FreeDerivatives y (ρ/2) r G := by
  intro m
  obtain ⟨C, hC, hc⟩ := hF m
  refine ⟨C, hC, fun g hg => ?_⟩
  have hg' : Near y ρ g := fun j =>
    (hg j).trans (Metric.closedBall_subset_closedBall (by linarith))
  rw [hG g hg]
  refine ⟨(hc g hg').1, fun i σ => ?_⟩
  have hs : tsupport ((der σ)^[m] (g i)) ⊆ Metric.closedBall (y i) (ρ/2) := by
    clear hc
    induction m with
    | zero => exact hg i
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (SchwartzMap.tsupport_lineDerivOp_subset _ _).trans ih
  rw [hG]
  · exact (hc g hg').2 i σ
  · intro j
    by_cases hj : j = i
    · subst j
      rw [Function.update_self]
      exact hs
    · rw [Function.update_of_ne hj]
      exact hg j

end Local

theorem localNode : LocalNode := by
  intro decay rebuild V _ _ W hW shells k y v hy
  obtain ⟨ρ, hρ, r, hsep, hfree⟩ := shells k y v hy
  choose T hT hone using fun j => Local.cutoff (y j) hρ
  obtain ⟨L, hL⟩ := Local.multilinear hW v hsep T hT
  have he (g : Fin k → Test) (hg : Near y (ρ/2) g) : L g = W (word v g) := by
    rw [hL, show (fun j => T j (g j)) = g from funext fun j => hone j (g j) (hg j)]
  have hf := Local.transfer hρ hfree he
  obtain ⟨C, -, hc⟩ := hf 0
  have hp : 0 < ρ/2 := by positivity
  obtain ⟨H, hd, hint⟩ := rebuild k y (ρ/2) r L hp (⟨C, fun g hg => (hc g hg).1⟩)
    (decay k y (ρ/2) r L hp hf)
  refine ⟨ρ/2/4, by positivity, H, hd, fun g hg => ?_⟩
  have hg' : Near y (ρ/2) g := fun j =>
    (hg j).trans (Metric.closedBall_subset_closedBall (by linarith))
  exact (he g hg').symm.trans (hint g hg)

end
end TargetReconstruction.Words
