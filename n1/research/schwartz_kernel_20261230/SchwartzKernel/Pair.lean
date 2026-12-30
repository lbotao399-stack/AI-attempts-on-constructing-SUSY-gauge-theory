import SchwartzKernel.Flat
import LatticeDag.XiTransfer

/-! # The leaf `ConstantPair` -/

noncomputable section

open scoped SchwartzMap Topology
open MeasureTheory
open GoT (Test E4)
open LatticeGap.Xi (partialT)
open LatticeDag.Xi (Ok ConstantPair)

namespace SchwartzKernel

theorem Ok.of_apart {Q Z : Set E4} {f g : Test} (cf : HasCompactSupport f) (cg : HasCompactSupport g)
    (h : Apart Q Z (tsupport f) (tsupport g)) : Ok Q Z f g := ⟨⟨cf, h.1⟩, ⟨cg, h.2.1⟩, h.2.2⟩

/-- The derivative along a vector, in coordinates. -/
theorem pderiv_coord (v : E4) (f : Test) : SchwartzMap.pderivCLM ℂ v f = ∑ μ, (v μ : ℂ) • partialT μ f := by
  ext x
  have ap (s : Finset (Fin 4)) (F : Fin 4 → Test) : (∑ i ∈ s, F i : Test) x = ∑ i ∈ s, F i x := by
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, SchwartzMap.add_apply, ih]
  rw [ap]
  have hv : v = ∑ μ, v μ • EuclideanSpace.single μ (1 : ℝ) := by
    have := (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v
    simpa using this.symm
  change fderiv ℝ f x v = ∑ μ, (v μ : ℂ) • fderiv ℝ f x (EuclideanSpace.single μ (1 : ℝ))
  conv_lhs => rw [hv, map_sum]
  exact Finset.sum_congr rfl fun μ _ => by rw [map_smul]; rfl

theorem zero_sum {ℓ : Test → ℂ} {K : Set E4} (hK : IsClosed K)
    (lin : ∀ (c : ℂ) (f f' : Test), tsupport f ⊆ K → tsupport f' ⊆ K → ℓ (c • f + f') = c * ℓ f + ℓ f') (c : Fin 4 → ℂ) (F : Fin 4 → Test)
    (hF : ∀ i, tsupport (F i) ⊆ K) (h0 : ∀ i, ℓ (F i) = 0) : ℓ (∑ i, c i • F i) = 0 := by
  classical
  have z : ℓ 0 = 0 := by simpa using lin 1 0 0 (tsupport_zero_sub K) (tsupport_zero_sub K)
  have (s : Finset (Fin 4)) : tsupport (∑ i ∈ s, c i • F i : Test) ⊆ K ∧ ℓ (∑ i ∈ s, c i • F i) = 0 := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact ⟨tsupport_zero_sub K, z⟩
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      refine ⟨(suppIn K hK).add_mem ((suppIn K hK).smul_mem (c i) (hF i)) ih.1, ?_⟩
      rw [lin _ _ _ (hF i) ih.1, h0, ih.2, mul_zero, add_zero]
  exact (this Finset.univ).2

theorem partial_sub (μ : Fin 4) (f : Test) : tsupport (partialT μ f) ⊆ tsupport f := tsupport_pderiv f _

/-- A bound by a product of seminorms, seen as a bound in one variable. -/
theorem one_bound {ℓ : Test → ℂ} {K : Set E4} {C a : ℝ} (ha : 0 ≤ a) (S : Finset (ℕ × ℕ))
    (h : ∀ f : Test, tsupport f ⊆ K → ‖ℓ f‖ ≤ C * (S.sup (schwartzSeminormFamily ℂ E4 ℂ) f * a)) :
    ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ f : Test, tsupport f ⊆ K → ‖ℓ f‖ ≤ C * sn m f := by
  obtain ⟨m, hm⟩ := sup_le_sn (V := E4) S
  refine ⟨|C| * a, m, by positivity, fun f hf => (h f hf).trans ?_⟩
  have n : 0 ≤ S.sup (schwartzSeminormFamily ℂ E4 ℂ) f := apply_nonneg _ _
  calc C * (S.sup (schwartzSeminormFamily ℂ E4 ℂ) f * a) ≤ |C| * (S.sup (schwartzSeminormFamily ℂ E4 ℂ) f * a) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (mul_nonneg n ha)
    _ ≤ |C| * (sn m f * a) := by gcongr; exact hm f
    _ = |C| * a * sn m f := by ring

/-- **The leaf.** -/
theorem constantPair : ConstantPair := by
  intro Q Z hQ cQ _ hZ cZ B l₁ l₂ bd der
  have F : Flat Q Z B := by
    have loc₁ : ∀ K (g : Test), IsCompact K → HasCompactSupport g → Apart Q Z K (tsupport g) → Loc K fun f => B f g := by
      intro K g hK cg ok
      have o {f : Test} (hf : tsupport f ⊆ K) : Ok Q Z f g :=
        Ok.of_apart (hK.of_isClosed_subset (isClosed_tsupport _) hf) cg (ok.mono hf subset_rfl)
      refine ⟨fun c f f' hf hf' => l₁ c f f' g (o hf) (o hf'), ?_⟩
      obtain ⟨C, S, h⟩ := bd K (tsupport g) hK cg.isCompact ok.1 ok.2.1 ok.2.2
      exact one_bound (apply_nonneg (S.sup (schwartzSeminormFamily ℂ E4 ℂ)) g) S fun f hf => h f g hf subset_rfl
    have loc₂ : ∀ L (f : Test), IsCompact L → HasCompactSupport f → Apart Q Z (tsupport f) L → Loc L (B f) := by
      intro L f hL cf ok
      have o {g : Test} (hg : tsupport g ⊆ L) : Ok Q Z f g :=
        Ok.of_apart cf (hL.of_isClosed_subset (isClosed_tsupport _) hg) (ok.mono subset_rfl hg)
      refine ⟨fun c g g' hg hg' => l₂ c f g g' (o hg) (o hg'), ?_⟩
      obtain ⟨C, S, h⟩ := bd (tsupport f) L cf.isCompact hL ok.1 ok.2.1 ok.2.2
      exact one_bound (apply_nonneg (S.sup (schwartzSeminormFamily ℂ E4 ℂ)) f) S fun g hg => by
        rw [mul_comm (S.sup (schwartzSeminormFamily ℂ E4 ℂ) g)]; exact h f g subset_rfl hg
    refine ⟨loc₁, loc₂, fun v f g cf cg ok => ?_, fun v f g cf cg ok => ?_⟩
    · rw [pderiv_coord]
      exact zero_sum (ℓ := fun f => B f g) (isClosed_tsupport f) (loc₁ _ g cf.isCompact cg ok).lin _ _ (fun μ => partial_sub μ f)
        fun μ => (der μ f g (Ok.of_apart cf cg ok)).1
    · rw [pderiv_coord]
      exact zero_sum (isClosed_tsupport g) (loc₂ _ f cg.isCompact cf ok).lin _ _ (fun μ => partial_sub μ g)
        fun μ => (der μ f g (Ok.of_apart cf cg ok)).2
  have dim : 1 < Module.rank ℝ E4 := by
    rw [← Module.finrank_eq_rank ℝ E4, finrank_euclideanSpace_fin]; norm_num
  obtain ⟨c, hc⟩ := F.constant hQ cQ hZ cZ dim
  exact ⟨c, fun f g ok => hc f g ok.1.1 ok.2.1.1 ⟨ok.1.2, ok.2.1.2, ok.2.2⟩⟩

end SchwartzKernel
