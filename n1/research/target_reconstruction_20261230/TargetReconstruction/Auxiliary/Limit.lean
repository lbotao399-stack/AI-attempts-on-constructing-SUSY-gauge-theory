import TargetReconstruction.Statements.Auxiliary
import TargetReconstruction.Periodic.EnergyWords

/-! # The limit of approximately positive forms is positive -/

namespace TargetReconstruction
open Filter Paper
open scoped Topology ComplexConjugate
namespace Auxiliary

variable {V : Type} {d : ℝ}

/-- A finite word in the open half has a distance from the two planes. -/
theorem margin {w : Word V} (hc : ∀ e ∈ w, HasCompactSupport e.2) (hw : InHalf d w) :
    ∃ η > 0, ∀ e ∈ w, ∀ x ∈ tsupport e.2, -(d/2) + η ≤ x 3 ∧ x 3 ≤ -η := by
  induction w with
  | nil => exact ⟨1, one_pos, by simp⟩
  | cons e w ih =>
    obtain ⟨η, hη, h⟩ := ih (fun e he => hc e (List.mem_cons_of_mem _ he)) (fun e he => hw e (List.mem_cons_of_mem _ he))
    obtain ⟨δ, hδ, k⟩ : ∃ δ > 0, ∀ x ∈ tsupport e.2, -(d/2) + δ ≤ x 3 ∧ x 3 ≤ -δ := by
      by_cases hn : (tsupport e.2).Nonempty
      · have hK : IsCompact (tsupport e.2) := hc e List.mem_cons_self
        obtain ⟨a, ha, hmin⟩ := hK.exists_isMinOn hn (f := fun x : Space => x 3) (by fun_prop)
        obtain ⟨b, hb, hmax⟩ := hK.exists_isMaxOn hn (f := fun x : Space => x 3) (by fun_prop)
        have ha' := hw e List.mem_cons_self a ha
        have hb' := hw e List.mem_cons_self b hb
        refine ⟨min (a 3 + d/2) (-b 3), lt_min (by linarith) (by linarith), fun x hx => ?_⟩
        have h1 : a 3 ≤ x 3 := hmin hx
        have h2 : x 3 ≤ b 3 := hmax hx
        exact ⟨by linarith [min_le_left (a 3 + d/2) (-b 3)], by linarith [min_le_right (a 3 + d/2) (-b 3)]⟩
      · exact ⟨1, one_pos, fun x hx => (hn ⟨x, hx⟩).elim⟩
    refine ⟨min η δ, lt_min hη hδ, List.forall_mem_cons.2 ⟨fun x hx => ?_, fun f hf x hx => ?_⟩⟩
    · exact ⟨by linarith [k x hx, min_le_right η δ], by linarith [k x hx, min_le_right η δ]⟩
    · exact ⟨by linarith [h f hf x hx, min_le_left η δ], by linarith [h f hf x hx, min_le_left η δ]⟩

variable [AddCommGroup V] [Module ℂ V] {o : Ops V}

private lemma period_flip (x y : Space) (d : ℝ) (n : Fin 4 → ℤ) :
    ‖x - y - d • (WithLp.toLp 2 fun μ => (n μ : ℝ) : Space)‖ =
      ‖Periodic.mirror 3 y - Periodic.mirror 3 x - d • (WithLp.toLp 2 fun μ => ((if μ = 3 then n μ else -n μ : ℤ) : ℝ) : Space)‖ := by
  rw [← (Periodic.mirror 3).norm_map, ← norm_neg]
  congr 1
  ext μ
  by_cases h : μ = 3 <;> simp [Periodic.mirror_apply, h] <;> ring

/-- The reflected word and a word of the half together are separate. -/
theorem separate (hd : 0 < d) {w w' v : Word V} (hw : Separate d w ∧ InHalf d w) (hv : Separate d v ∧ InHalf d v) (h : Reflected o w w') :
    Separate d (w' ++ v) := by
  obtain rfl := Periodic.Energy.eq_rf h
  obtain ⟨⟨ε, hε, hc, hs⟩, hi⟩ := hw
  obtain ⟨⟨ε', hε', hc', hs'⟩, hi'⟩ := hv
  obtain ⟨η, hη, hm⟩ := margin hc hi
  obtain ⟨η', hη', hm'⟩ := margin hc' hi'
  refine ⟨min (min ε ε') (min η η'), lt_min (lt_min hε hε') (lt_min hη hη'), ?_, List.pairwise_append.2 ⟨?_, ?_, ?_⟩⟩
  · intro e he
    rcases List.mem_append.1 he with he | he
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 he)
      exact Periodic.Energy.compact_refl (hc p hp)
    · exact hc' e he
  · rw [Periodic.Energy.rf, List.pairwise_reverse, List.pairwise_map]
    refine hs.imp fun {a b} k x hx y hy n => ?_
    rw [period_flip]
    exact (min_le_left _ _).trans ((min_le_left _ _).trans (k _ (Periodic.Energy.refl_supp hy) _ (Periodic.Energy.refl_supp hx) _))
  · exact hs'.imp fun k x hx y hy n => (min_le_left _ _).trans ((min_le_right _ _).trans (k x hx y hy n))
  · intro e he f hf x hx y hy n
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 he)
    have a := hm p hp _ (Periodic.Energy.refl_supp hx)
    have b := hm' f hf y hy
    rw [Periodic.mirror_apply, if_pos rfl] at a
    refine (min_le_right _ _).trans (le_trans ?_ (PiLp.norm_apply_le _ 3))
    have e3 : (x - y - d • (WithLp.toLp 2 fun μ => (n μ : ℝ) : Space)) 3 = x 3 - y 3 - d * n 3 := by simp
    rw [e3, Real.norm_eq_abs, le_abs]
    have l := min_le_left η η'
    rcases le_or_gt (n 3) 0 with h0 | h0
    · left
      have : (n 3 : ℝ) ≤ 0 := by exact_mod_cast h0
      nlinarith
    · right
      have : (1 : ℝ) ≤ n 3 := by exact_mod_cast h0
      nlinarith

end Auxiliary

/-- **The limit of approximately positive forms is positive.** -/
theorem positiveFromApproximate : PositiveFromApproximate := by
  intro V _ _ o d G S hd hG h k c w w' hw hr
  have lim : Tendsto (fun n => ∑ i, ∑ j, conj (c i) * c j * G n (w' i ++ w j)) atTop (𝓝 (∑ i, ∑ j, conj (c i) * c j * S (w' i ++ w j))) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (hG _ (Auxiliary.separate hd (hw i) (hw j) (hr i))).const_mul _
  have hC : IsClosed ((fun r : ℝ => (r : ℂ)) '' Set.Ici 0) := Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ isClosed_Ici
  have : (∑ i, ∑ j, conj (c i) * c j * S (w' i ++ w j)) ∈ (fun r : ℝ => (r : ℂ)) '' Set.Ici 0 := by
    rw [← hC.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, ⟨r, hr0, hn⟩, hl⟩ := ((h k c w w' hw hr (ε/2) (half_pos hε)).and_eventually (Metric.tendsto_nhds.1 lim (ε/2) (half_pos hε))).exists
    refine ⟨r, ⟨r, hr0, rfl⟩, ?_⟩
    rw [dist_comm] at hl
    exact (dist_triangle _ _ _).trans_lt (by rw [Complex.dist_eq (∑ i, ∑ j, conj (c i) * c j * G n (w' i ++ w j))]; linarith)
  obtain ⟨r, hr0, h⟩ := this
  exact ⟨r, hr0, h.symm⟩

end TargetReconstruction
