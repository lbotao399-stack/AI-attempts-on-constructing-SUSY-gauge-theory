import OrderedWindow
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # A positive time-ordered test equal to one on a prescribed window

The smaller closed window lies in the interior of the larger one. Smooth
nonnegative functions supported exactly on that interior and on the
complement of the smaller window have a strictly positive sum. Dividing
the first function by this sum gives the cutoff, including for empty windows.
-/
set_option maxHeartbeats 600000
set_option maxRecDepth 4000
namespace Paper.Occupied
open scoped SchwartzMap ContDiff
noncomputable section
variable {j : ℕ}

theorem orderedWindow_closed (r : ℕ) :
    IsClosed {y : Fin j → Space | orderedWindow r y} := by
  simp only [orderedWindow,Set.setOf_and,Set.setOf_forall]
  refine (isClosed_le continuous_norm continuous_const).inter ?_
  refine isClosed_iInter fun i => isClosed_iInter fun k => isClosed_iInter fun _ => ?_
  exact isClosed_le continuous_const
    (show Continuous (fun y : Fin j → Space => y i 3 - y k 3) by fun_prop)

theorem orderedWindow_compact (r : ℕ) :
    IsCompact {y : Fin j → Space | orderedWindow r y} := by
  refine (isCompact_closedBall (0 : Fin j → Space) ((r:ℝ)+1)).of_isClosed_subset
    (orderedWindow_closed r) ?_
  intro y hy
  rw [Metric.mem_closedBall,dist_zero_right]
  exact hy.1

theorem orderedWindow_interior (r : ℕ) :
    {y : Fin j → Space | orderedWindow r y} ⊆
      interior {y | orderedWindow (r+1) y} := by
  let b : ℝ := ((r+1:ℕ):ℝ)+1
  have hb : (r:ℝ)+1 < b := by
    unfold b
    rw [Nat.cast_add,Nat.cast_one]
    exact lt_add_one _
  have hpos : 0 < (r:ℝ)+1 := by positivity
  have hgap : b⁻¹ < ((r:ℝ)+1)⁻¹ := (inv_lt_inv₀ (hpos.trans hb) hpos).2 hb
  let U := {y : Fin j → Space | ‖y‖ < b ∧ ∀ i k, i < k → b⁻¹ < y i 3 - y k 3}
  have ho : IsOpen U := by
    simp only [U,Set.setOf_and,Set.setOf_forall]
    refine (isOpen_lt continuous_norm continuous_const).inter ?_
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun k =>
      isOpen_iInter_of_finite fun _ => ?_
    exact isOpen_lt continuous_const
      (show Continuous (fun y : Fin j → Space => y i 3 - y k 3) by fun_prop)
  have hu : U ⊆ {y | orderedWindow (r+1) y} :=
    fun _ hy => ⟨hy.1.le,fun i k hik => (hy.2 i k hik).le⟩
  exact fun _ hy => interior_maximal hu ho
    ⟨hy.1.trans_lt hb,fun i k hik => hgap.trans_le (hy.2 i k hik)⟩

theorem orderedWindow_cutoff (j r : ℕ) :
    ∃ f : 𝓢(Fin j → Space,ℂ), TimeOrdered f ∧
      (∀ y, (f y).re ∈ Set.Icc 0 1) ∧ (∀ y, (f y).im = 0) ∧
      (∀ y, orderedWindow r y → f y = 1) ∧
      ∀ y ∈ tsupport f, orderedWindow (r+1) y := by
  let A := {y : Fin j → Space | orderedWindow r y}
  let B := {y : Fin j → Space | orderedWindow (r+1) y}
  have hA : IsClosed A := orderedWindow_closed r
  have hB : IsCompact B := orderedWindow_compact (r+1)
  have hAB : A ⊆ interior B := orderedWindow_interior r
  obtain ⟨g,gs,gd,gr⟩ := (isOpen_interior (s := B)).exists_contDiff_support_eq (n := ⊤)
  obtain ⟨h,hs,hd,hr⟩ := hA.isOpen_compl.exists_contDiff_support_eq (n := ⊤)
  have gp (y) : 0 ≤ g y := (gr (Set.mem_range_self y)).1
  have hp (y) : 0 ≤ h y := (hr (Set.mem_range_self y)).1
  have gn (y) (hy : y ∈ A) : g y ≠ 0 := by
    change y ∈ Function.support g
    rw [gs]
    exact hAB hy
  have pos (y) : 0 < g y + h y := by
    by_cases hy : y ∈ A
    · exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne (gp y) (gn y hy).symm) (hp y)
    · have hn : h y ≠ 0 := by
        change y ∈ Function.support h
        rw [hs]
        exact hy
      exact add_pos_of_nonneg_of_pos (gp y) (lt_of_le_of_ne (hp y) hn.symm)
  let q := fun y => g y / (g y + h y)
  have hq : ContDiff ℝ ∞ q := gd.div (gd.add hd) (fun y => (pos y).ne')
  let F := Complex.ofRealCLM ∘ q
  have hF : ContDiff ℝ ∞ F := Complex.ofRealCLM.contDiff.comp hq
  have hsub : tsupport F ⊆ B := by
    refine closure_minimal ?_ hB.isClosed
    intro y hy
    apply interior_subset (s := B)
    rw [← gs]
    change g y ≠ 0
    intro hgy
    apply hy
    change ((g y / (g y + h y) : ℝ) : ℂ) = 0
    rw [hgy,zero_div,Complex.ofReal_zero]
  have hc : HasCompactSupport F := hB.of_isClosed_subset (isClosed_tsupport F) hsub
  refine ⟨hc.toSchwartzMap hF,⟨hc,?_⟩,?_,fun _ => rfl,?_,fun _ hy => hsub hy⟩
  · intro y hy i k hik
    exact orderedWindow_time (hsub hy) hik
  · intro y
    change g y / (g y + h y) ∈ Set.Icc (0:ℝ) 1
    exact ⟨div_nonneg (gp y) (pos y).le,
      div_le_one_of_le₀ (le_add_of_nonneg_right (hp y)) (pos y).le⟩
  · intro y hy
    have hz : h y = 0 := by
      by_contra hn
      have he : y ∈ Function.support h := hn
      rw [hs] at he
      exact he hy
    change ((g y / (g y + h y) : ℝ) : ℂ) = 1
    rw [hz,add_zero,div_self (gn y hy),Complex.ofReal_one]

theorem orderedWindow_probe (j r : ℕ) :
    ∃ f : 𝓢(Fin j → Space,ℂ), TimeOrdered f ∧
      (∀ y, 0 ≤ (f y).re) ∧ (∀ y, (f y).im = 0) ∧
      (∀ y, orderedWindow r y → 1 ≤ (f y).re) ∧
      ∀ y ∈ tsupport f, orderedWindow (r+1) y := by
  obtain ⟨f,hf,hp,hi,he,hs⟩ := orderedWindow_cutoff j r
  exact ⟨f,hf,fun y => (hp y).1,hi,fun y hy => by simp [he y hy],hs⟩

end
end Paper.Occupied
