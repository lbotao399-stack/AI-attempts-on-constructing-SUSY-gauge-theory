import D4Bridge.BlockRead
import D4Bridge.TestComplete

/-!
# Automatic continuity of the full output column

For each test, compare every cutoff with a single sufficiently large
cutoff by nesting or the native norm-tail estimate. Uniform boundedness
then gives one continuous seminorm for that input band.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ i, 0 ≤ e i)
    (B : SpaceTest → NativeCutBlocks S e)
    (D : ℕ → ℕ → ℕ → H →L[ℂ] H)

omit [CompleteSpace H] in
theorem column_bound (A : NativeCutBlocks S e) (m : ℕ) :
    ∃ C : ℝ, ∀ l i, ‖A.data l m i‖ ≤ C := by
  obtain ⟨N,hN⟩ := A.tail m 1 zero_lt_one
  obtain ⟨C,hC⟩ := A.size N m
  refine ⟨1+C,fun l i => ?_⟩
  rcases le_total l N with h|h
  · have eq := A.left_nest h m i
    rw [← eq]
    refine (norm_mul_le _ _).trans ?_
    exact ((mul_le_of_le_one_left (norm_nonneg _) (S.cut_band _).contraction).trans
      (hC i)).trans (le_add_of_nonneg_left zero_le_one)
  · have d := (norm_add_le (A.data l m i - A.data N m i) (A.data N m i)).trans
      (add_le_add (hN l N h le_rfl i) (hC i))
    rwa [sub_add_cancel] at d

variable (hread : Tested S e B D)
include he hread in
theorem column_cost (m : ℕ) :
    ∃ P : Seminorm ℂ SpaceTest, Continuous P ∧ ∀ f l i, ‖(B f).data l m i‖ ≤ P f := by
  letI := test_barrelled Momentum
  choose L hL using fun j : ℕ × ℕ => block_read S e he B D hread j.1 m j.2
  let p (j : ℕ × ℕ) := (normSeminorm ℂ (H →L[ℂ] H)).comp (L j).toLinearMap
  have val (j : ℕ × ℕ) (f) : p j f = ‖(B f).data j.1 m j.2‖ := by
    change ‖L j f‖ = _
    rw [hL]
  have bdd : BddAbove (range p) := by
    rw [Seminorm.bddAbove_range_iff]
    intro f
    obtain ⟨C,h⟩ := column_bound S e (B f) m
    exact ⟨C,by rintro _ ⟨j,rfl⟩; exact (val j f).le.trans (h _ _)⟩
  refine ⟨⨆ j, p j,?_,?_⟩
  · rw [Seminorm.coe_iSup_eq bdd]
    exact Seminorm.continuous_iSup p (fun j => (L j).continuous.norm) bdd
  · intro f l i
    rw [← val (l,i) f]
    exact (le_ciSup bdd (l,i)) f

include he hread in
theorem block_add (f g : SpaceTest) (l m i : ℕ) :
    (B (f+g)).data l m i = (B f).data l m i + (B g).data l m i := by
  obtain ⟨L,hL⟩ := block_read S e he B D hread l m i
  rw [← hL,← hL,← hL,map_add]

include he hread in
theorem block_scale (c : ℂ) (f : SpaceTest) (l m i : ℕ) :
    (B (c • f)).data l m i = c • (B f).data l m i := by
  obtain ⟨L,hL⟩ := block_read S e he B D hread l m i
  rw [← hL,← hL,map_smul]

#print axioms XuGap.NativeSchwartz.column_bound
#print axioms XuGap.NativeSchwartz.column_cost
#print axioms XuGap.NativeSchwartz.block_add
#print axioms XuGap.NativeSchwartz.block_scale
end XuGap.NativeSchwartz
