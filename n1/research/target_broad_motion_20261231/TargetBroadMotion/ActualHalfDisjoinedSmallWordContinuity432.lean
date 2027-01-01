import TargetBroadOSCore.ActualHalfDisjoinedSmallCellBound432

/-! Bridge module combining:
1. `TargetReconstruction.Words.Local.{cutoff, disjoined, split_word, multilinear}`
   verbatim from `origin/work/word-inputs-20261231:TargetReconstruction/Words/Local.lean`
   (matching Packet 220's `ActualHalfDisjoinedLocalMultilinear432` specification).
2. `TargetReconstruction.Periodic.Chain.Broad.smallWordShiftTendsto` proved
   directly from `TargetBroadOSCore.ActualHalfDisjoinedSmallCellBound432.smallDisjoinedBound`
   and `TargetBroadOSCore.ActualHalfDisjoinedShiftContinuity432.size_shift_sub`
   via finite multilinear telescoping. -/

namespace TargetReconstruction.Words
open Paper TargetReconstruction.Periodic
open scoped ContDiff
noncomputable section

namespace Local

variable {V : Type} {k : ℕ} {ρ : ℝ} {y : Fin k → Space}

lemma cutoff (z : Space) (hρ : 0 < ρ) :
    ∃ T : Test →ₗ[ℂ] Test, (∀ f, tsupport (T f) ⊆ Metric.closedBall z ρ) ∧
      ∀ f : Test, tsupport f ⊆ Metric.closedBall z (ρ / 2) → T f = f := by
  let b : ContDiffBump z := ⟨ρ / 2, ρ, by positivity, by linarith⟩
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

lemma disjoined (v : Fin k → V)
    (hsep : ∀ i j, i ≠ j → Disjoint (Metric.closedBall (y i) ρ) (Metric.closedBall (y j) ρ))
    {g : Fin k → Test} (hg : Near y ρ g) : Disjoined (word v g) := by
  constructor
  · intro e he
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
    exact (isCompact_closedBall (y i) ρ).of_isClosed_subset (isClosed_tsupport _) (hg i)
  · exact List.pairwise_ofFn.mpr fun i j hij => (hsep i j hij.ne).mono (hg i) (hg j)

lemma split_word (v : Fin k → V) (T : Fin k → Test →ₗ[ℂ] Test)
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

lemma multilinear (hW : SmearedLaws W) (v : Fin k → V)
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

end Local
end
end TargetReconstruction.Words

namespace TargetReconstruction.Periodic.Chain.Broad
open Matrix Complex MeasureTheory Filter Paper Metric TargetReconstruction
open TargetReconstruction.Periodic TargetReconstruction.Periodic.Chain TargetReconstruction.Words
open scoped Topology SchwartzMap ComplexConjugate BigOperators
noncomputable section
variable {V α : Type} [AddCommGroup V] [Module ℂ V] {W : Word V → ℂ}

theorem smallWordShiftTendsto {k : ℕ} {ℓ ρ δ : ℝ}
    (hℓ : 0 < ℓ) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hq : ((k : ℝ) + 1) * (4 * ρ) ≤ ℓ)
    (law : SmearedLaws W) (C : Constants V)
    (bound : ∀ κ c w, InCells ℓ κ c w → ‖W w‖ ≤ C.factors κ c w)
    (y : Fin k → Space) (v : Fin k → V) (g : Fin k → Test)
    (far : ∀ i j, i ≠ j → 2 * ρ + δ ≤ dist (y i) (y j))
    (hpiece : ∀ i, tsupport (g i) ⊆ closedBall (y i) (ρ / 4))
    (a : α → Fin k → Space) (l : Filter α)
    (ha : ∀ i, Tendsto (fun t => a t i) l (𝓝 0)) :
    Tendsto (fun t => W (word v fun i => shift (a t i) (g i))) l (𝓝 (W (word v g))) := by
  classical
  have hsepBall (i j : Fin k) (hij : i ≠ j) :
      Disjoint (closedBall (y i) ρ) (closedBall (y j) ρ) := by
    refine Set.disjoint_left.2 fun x hxi hxj => ?_
    have h1 := mem_closedBall.mp hxi
    have h2 := mem_closedBall.mp hxj
    rw [dist_comm] at h1
    linarith [far i j hij, dist_triangle (y i) x (y j)]
  choose T hT hOne using fun i => Local.cutoff (y i) hρ
  obtain ⟨L, hL⟩ := Local.multilinear law v hsepBall T hT
  have hread (z : Fin k → Test) (hz : ∀ i, tsupport (z i) ⊆ closedBall (y i) (ρ / 2)) :
      L z = W (word v z) := by
    rw [hL, show (fun j => T j (z j)) = z from funext fun j => hOne j _ (hz j)]
  have hnear : ∀ᶠ t in l, ∀ i, ‖a t i‖ ≤ ρ / 4 := by
    refine eventually_all.mpr fun i => ?_
    have h := (continuous_norm.tendsto (0 : Space)).comp (ha i)
    exact (h.eventually (Iio_mem_nhds (show ‖(0 : Space)‖ < ρ / 4 by simp; positivity))).mono
      fun _ ht => le_of_lt ht
  have hgHalf (i : Fin k) : tsupport (g i) ⊆ closedBall (y i) (ρ / 2) :=
    (hpiece i).trans (closedBall_subset_closedBall (by linarith))
  have hshiftHalf (t : α) (ht : ∀ i, ‖a t i‖ ≤ ρ / 4) (i : Fin k) :
      tsupport (shift (a t i) (g i)) ⊆ closedBall (y i) (ρ / 2) := by
    intro x hx
    have h := mem_closedBall.mp (hpiece i (shift_supp hx))
    rw [mem_closedBall, dist_eq_norm]
    rw [dist_eq_norm] at h
    have hh := norm_add_le ((x - a t i) - y i) (a t i)
    have he : (x - a t i) - y i + a t i = x - y i := by abel
    rw [he] at hh
    linarith [ht i]
  have hsubHalf (t : α) (ht : ∀ i, ‖a t i‖ ≤ ρ / 4) (i : Fin k) :
      tsupport (shift (a t i) (g i) - g i) ⊆ closedBall (y i) (ρ / 2) := by
    refine closure_minimal ?_ isClosed_closedBall
    intro x hx
    by_contra hn
    apply hx
    have h1 : shift (a t i) (g i) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hn (hshiftHalf t ht i h)
    have h2 : g i x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hn (hgHalf i h)
    change shift (a t i) (g i) x - g i x = 0
    rw [h1, h2, sub_self]
  let A : Finset V := Finset.univ.image v
  let ε : ℝ := min (min ρ δ) 1
  have hε : 0 < ε := lt_min (lt_min hρ hδ) one_pos
  have heρ : ε ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
  have heδ : ε ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  have he1 : ε ≤ 1 := min_le_right _ _
  have hfac : 0 ≤ factor C ⟨A, ε⟩ := (factor_pos C hε).le
  have hBound (z : Fin k → Test) (hz : ∀ i, tsupport (z i) ⊆ closedBall (y i) (ρ / 2)) :
      ‖L z‖ ≤ ∏ i : Fin k, (factor C ⟨A, ε⟩ * size (C.r A) (z i)) := by
    rw [hread z hz]
    have hBall (i : Fin k) : tsupport (z i) ⊆ closedBall (y i) ρ :=
      (hz i).trans (closedBall_subset_closedBall (by linarith))
    have hdisj : Disjoined (word v z) := Local.disjoined v hsepBall hBall
    have hA : ∀ p ∈ word v z, p.1 ∈ A := by
      intro p hp
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      exact Finset.mem_image_of_mem v (Finset.mem_univ i)
    have hsep : (word v z).Pairwise (Sep δ) := by
      apply List.pairwise_ofFn.mpr
      intro i j hij x hx z' hz'
      have h1 := mem_closedBall.mp (hBall i hx)
      have h2 := mem_closedBall.mp (hBall j hz')
      rw [dist_comm] at h1
      have htri := dist_triangle (y i) x (y j)
      have htri2 := dist_triangle x z' (y j)
      have hxz : dist x z' = ‖x - z'‖ := dist_eq_norm x z'
      linarith [far i j hij.ne, h1, h2, htri, htri2, hxz]
    have hsmall : ∀ p ∈ word v z, Chain.Near ρ p := by
      intro p hp
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      refine ⟨y i, fun x hx μ => ?_⟩
      have h1 := mem_closedBall.mp (hBall i hx)
      rw [dist_eq_norm] at h1
      have hcoord : |x μ - y i μ| ≤ ‖x - y i‖ := by
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y i) μ
      exact hcoord.trans h1
    have hlen : ((word v z).length + 1 : ℝ) * (4 * ρ) ≤ ℓ := by
      simpa [word] using hq
    have hsb := smallDisjoinedBound hℓ hρ hε heρ heδ he1 law C bound A (word v z)
      hdisj hA hsep hsmall hlen
    refine hsb.trans ?_
    simp [word, List.map_ofFn, List.prod_ofFn]
  let u (t : α) (m : ℕ) (i : Fin k) : Test :=
    if i.val < m then shift (a t i) (g i) else g i
  have hu0 (t : α) : u t 0 = g := by
    funext i; simp [u]
  have huk (t : α) : u t k = fun i => shift (a t i) (g i) := by
    funext i; simp [u, i.isLt]
  have hstep (t : α) (m : Fin k) :
      L (u t (m.val + 1)) - L (u t m.val) =
        L (Function.update (u t m.val) m (shift (a t m) (g m) - g m)) := by
    have h1 : u t (m.val + 1) = Function.update (u t m.val) m (shift (a t m) (g m)) := by
      funext i
      by_cases hi : i = m
      · subst hi; simp [u]
      · have hne : i.val ≠ m.val := fun h => hi (Fin.ext h)
        have hlt : (i.val < m.val + 1) ↔ (i.val < m.val) := by omega
        simp [u, hi, hlt]
    have h2 : u t m.val = Function.update (u t m.val) m (g m) := by
      funext i
      by_cases hi : i = m
      · subst hi; simp [u]
      · simp [hi]
    have hadd := L.map_update_add (u t m.val) m (shift (a t m) (g m) - g m) (g m)
    rw [sub_add_cancel, ← h1, ← h2] at hadd
    linear_combination hadd
  have hterm (m : Fin k) :
      Tendsto (fun t => L (u t (m.val + 1)) - L (u t m.val)) l (𝓝 0) := by
    let B : ℝ := (∏ i ∈ Finset.univ.erase m, (factor C ⟨A, ε⟩ * size (C.r A) (g i))) *
      (factor C ⟨A, ε⟩ * size (C.r A + 1) (g m))
    have hB0 : Tendsto (fun t => B * ‖a t m‖) l (𝓝 0) := by
      have h := (continuous_norm.tendsto (0 : Space)).comp (ha m)
      simpa using tendsto_const_nhds.mul h
    refine squeeze_zero_norm' ?_ hB0
    filter_upwards [hnear] with t ht
    rw [hstep t m]
    let z : Fin k → Test := Function.update (u t m.val) m (shift (a t m) (g m) - g m)
    have hz : ∀ i, tsupport (z i) ⊆ closedBall (y i) (ρ / 2) := by
      intro i
      by_cases hi : i = m
      · subst hi; simpa [z] using hsubHalf t ht i
      · simp only [z, Function.update_of_ne hi, u]
        split_ifs
        · exact hshiftHalf t ht i
        · exact hgHalf i
    refine (hBound z hz).trans ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
    have hm_le : factor C ⟨A, ε⟩ * size (C.r A) (z m) ≤
        factor C ⟨A, ε⟩ * (‖a t m‖ * size (C.r A + 1) (g m)) := by
      simp only [z, Function.update_self]
      exact mul_le_mul_of_nonneg_left (size_shift_sub (C.r A) (a t m) (g m)) hfac
    have hrest : ∏ i ∈ Finset.univ.erase m, (factor C ⟨A, ε⟩ * size (C.r A) (z i)) ≤
        ∏ i ∈ Finset.univ.erase m, (factor C ⟨A, ε⟩ * size (C.r A) (g i)) := by
      apply Finset.prod_le_prod
      · intro i _
        exact mul_nonneg hfac (size_nonneg _ _)
      · intro i hi
        have hne : i ≠ m := (Finset.mem_erase.mp hi).1
        simp only [z, Function.update_of_ne hne, u]
        split_ifs
        · exact mul_le_mul_of_nonneg_left (size_shift (a t i) (g i) (C.r A)) hfac
        · exact le_rfl
    have hprod_nonneg : 0 ≤ ∏ i ∈ Finset.univ.erase m, (factor C ⟨A, ε⟩ * size (C.r A) (g i)) :=
      Finset.prod_nonneg fun i _ => mul_nonneg hfac (size_nonneg _ _)
    have hm_nonneg : 0 ≤ factor C ⟨A, ε⟩ * size (C.r A) (z m) :=
      mul_nonneg hfac (size_nonneg _ _)
    calc
      (factor C ⟨A, ε⟩ * size (C.r A) (z m)) *
          ∏ i ∈ Finset.univ.erase m, (factor C ⟨A, ε⟩ * size (C.r A) (z i))
        ≤ (factor C ⟨A, ε⟩ * (‖a t m‖ * size (C.r A + 1) (g m))) *
          ∏ i ∈ Finset.univ.erase m, (factor C ⟨A, ε⟩ * size (C.r A) (g i)) :=
            mul_le_mul hm_le hrest (Finset.prod_nonneg fun i _ => mul_nonneg hfac (size_nonneg _ _))
              (mul_nonneg hfac (mul_nonneg (norm_nonneg _) (size_nonneg _ _)))
      _ = B * ‖a t m‖ := by dsimp only [B]; ring
  have hsum : Tendsto (fun t => ∑ m : Fin k, (L (u t (m.val + 1)) - L (u t m.val))) l (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun m _ => hterm m
  have htele (t : α) : ∑ m : Fin k, (L (u t (m.val + 1)) - L (u t m.val)) =
      L (fun i => shift (a t i) (g i)) - L g := by
    rw [Fin.sum_univ_eq_sum_range (fun m => L (u t (m + 1)) - L (u t m)) k,
      Finset.sum_range_sub (fun m => L (u t m)) k, huk, hu0]
  have hdiff : Tendsto (fun t => L (fun i => shift (a t i) (g i)) - L g) l (𝓝 0) := by
    simpa only [htele] using hsum
  have hLlim : Tendsto (fun t => L (fun i => shift (a t i) (g i))) l (𝓝 (L g)) := by
    simpa using hdiff.add (tendsto_const_nhds (x := L g))
  rw [hread g hgHalf] at hLlim
  refine Tendsto.congr' ?_ hLlim
  filter_upwards [hnear] with t ht
  exact hread _ (hshiftHalf t ht)

end
end TargetReconstruction.Periodic.Chain.Broad
