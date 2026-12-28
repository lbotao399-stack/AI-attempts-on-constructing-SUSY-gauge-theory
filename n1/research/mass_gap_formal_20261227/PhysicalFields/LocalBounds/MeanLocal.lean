import LocalBounds.MeanKernel

/-!
# Moving a real even compact test past any fixed word

The cone criterion leaves a strict spacelike margin. Commutation is
only used on the given smooth domain of the original smears.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose Continuum
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 165000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e r : ℝ}
    {g : Generators m} {S Λ : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : Fields m t Λ} {a : Λ}
local notation "OpH" => H →L[ℂ] H

theorem Compose.compact_radius (t : Tests S) (f : t.compact) :
    ∃ b : ℝ, ∀ x ∈ tsupport (t.val f), |x 0| + ‖space x‖ < b := by
  have hc : Continuous (fun x : Spacetime => |x 0| + ‖space x‖) :=
    (continuous_apply _).abs.add space.continuous.norm
  obtain ⟨b,hb⟩ := (show IsCompact (tsupport (t.val f)) from f.property).bddAbove_image
    hc.continuousOn
  exact ⟨b+1,fun x hx => lt_of_le_of_lt (hb (mem_image_of_mem _ hx)) (lt_add_one b)⟩

theorem Compose.word_radius (t : Tests S) (w : List (Λ × t.compact)) :
    ∃ b : ℝ, ∀ z ∈ w, ∀ x ∈ tsupport (t.val z.2), |x 0| + ‖space x‖ < b := by
  induction w with
  | nil => exact ⟨0,by simp⟩
  | cons f w ih =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨c,hc⟩ := compact_radius t f.2
    refine ⟨max c b,fun z hz x hx => ?_⟩
    rcases List.mem_cons.mp hz with rfl | h
    · exact (hc x hx).trans_le (le_max_left _ _)
    · exact (hb _ h _ hx).trans_le (le_max_right _ _)

theorem Compose.word_commute (F : Fields m t Λ) (ha : F.parity a = false)
    (f : t.compact) (w : List (Λ × t.compact))
    (h : ∀ z ∈ w, Apart (tsupport (t.val f)) (tsupport (t.val z.2))) (v : D) :
    F.smear a f ((F.word w).act v) = (F.word w).act (F.smear a f v) := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    have hs := F.local_comm a z.1 f z.2 (h z (List.mem_cons_self ..))
    simp only [ha,Bool.false_and,Continuum.sign,Bool.false_eq_true,if_false,one_smul] at hs
    rw [F.word_cons]
    change F.smear a f (F.smear z.1 z.2 ((F.word w).act v)) =
      F.smear z.1 z.2 ((F.word w).act (F.smear a f v))
    rw [← ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    exact LinearMap.congr_fun hs _

theorem Compose.far_word (g : Generators m) (ha : F.parity a = false)
    (f : t.compact) (w : List (Λ × t.compact)) :
    ∃ R : ℝ, ∀ y : Spacetime, |y 0| + R ≤ y 1 →
      m.move (-y) (F.smear a f (m.move y ((F.word w).act s.Ω))) =
        (F.word w).act (m.move (-y) (F.smear a f s.Ω)) := by
  obtain ⟨b,hb⟩ := compact_radius t f
  obtain ⟨c,hc⟩ := word_radius t w
  refine ⟨b+c+1,?_⟩
  intro y hy
  obtain ⟨f',hf',move⟩ := shift_field F a f y
  have hp : Apart (diamond y b) (diamond 0 c) := by
    refine diamond_apart ⟨0,?_⟩
    change b + c + |y 0 - 0| < |y 1 - 0|
    rw [sub_zero,sub_zero]
    exact lt_of_lt_of_le (by linarith : b+c+|y 0| < y 1) (le_abs_self _)
  have hm : ∀ z ∈ w, Apart (tsupport (t.val f')) (tsupport (t.val z.2)) := by
    intro z hz x hx u hu
    refine hp x ?_ u ?_
    · simpa only [diamond,mem_setOf_eq,map_sub,Pi.sub_apply] using hb _ (hf' x hx)
    · simpa only [diamond,mem_setOf_eq,map_zero,Pi.zero_apply,sub_zero] using hc _ hz _ hu
  have left (u : D) : m.move (-y) (m.move y u) = u := by
    apply Subtype.ext
    change m.U (-y) (m.U y (u:H)) = (u:H)
    rw [← ContinuousLinearMap.mul_apply,← m.add,neg_add_cancel,m.zero,ContinuousLinearMap.one_apply]
  have fix : m.move (-y) s.Ω = s.Ω := Subtype.ext (ground_fixed g _)
  rw [← move,left,word_commute F ha f' w hm,← move,fix]

#print axioms XuGap.Compose.compact_radius
#print axioms XuGap.Compose.word_radius
#print axioms XuGap.Compose.word_commute
#print axioms XuGap.Compose.far_word
end XuGap
