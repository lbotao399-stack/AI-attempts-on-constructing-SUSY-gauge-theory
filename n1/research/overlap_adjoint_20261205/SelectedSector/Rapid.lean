import SelectedSector.Variations
import XuGap.OriginalU06ActualLocality851
import XuGap.ActualCommonRNLorentzGraphBound

/-! A single sequence of unquotiented physical words approaches
any smooth vector in every graph seminorm at once. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


open NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : JointSpectrum H}

def Rapid (S : JointSpectrum H) (a : ℕ → S.resolution.smooth) (x : S.resolution.smooth) : Prop :=
  ∀ m, Tendsto (fun n => S.resolution.pieces.p m (a n - x)) atTop (𝓝 0)

theorem Rapid.map {a : ℕ → S.resolution.smooth} {x : S.resolution.smooth} (h : Rapid S a x)
    {A : Module.End ℂ S.resolution.smooth} (ha : ActualSeminormRegular S A) :
    Rapid S (fun n => A (a n)) (A x) := by
  intro m
  obtain ⟨k,C,hC,hb⟩ := ha m
  refine squeeze_zero (g:=fun n => C*S.resolution.pieces.p k (a n-x)) (fun _ => apply_nonneg _ _) (fun n => ?_) ?_
  · rw [←map_sub]
    exact hb _
  · simpa only [mul_zero] using (h k).const_mul C

theorem Rapid.origin [CompleteSpace H] {a b : ℕ → S.resolution.smooth} {u v : S.resolution.smooth}
    (ha : Rapid S a u) (hb : Rapid S b v) (M : OriginalU06HeatFamily851 S) :
    Tendsto (fun n => originalU06Origin851 M (a n) (b n)) atTop (𝓝 (originalU06Origin851 M u v)) := by
  obtain ⟨δ,hδ,h⟩ := (originalU06PointForm851 M).approximate (ha _) (hb _)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hδ
  have he := h n 0
  change ‖originalU06Read851 M 0 (a n) (b n) - originalU06Read851 M 0 u v‖ ≤ δ n at he
  simpa only [originalU06Read_zero851] using he

theorem Rapid.motion {L : Type} [Group L] [TopologicalSpace L] (P : LorentzAction S L) (g : L) :
    ActualSeminormRegular S (actualRNLorentzCore P g) := by
  obtain ⟨K,hk,h⟩ := P.bounded g
  exact fun m => ⟨m+2,2*(1+K)^m,by positivity,actualRNLorentzCore_graphBound P g hk h m⟩

variable {V : Type} [AddCommGroup V] [Module ℂ V] (D : Variations S V)

theorem Variations.rapid (x : S.resolution.smooth) : ∃ w : ℕ → V, Rapid S (D.read ∘ w) x := by
  have h (n : ℕ) : ∃ w, S.resolution.pieces.p n (D.read w - x) ≤ originalWordHeatTime851 n := by
    obtain ⟨a,ha⟩ := D.graph x n
    obtain ⟨k,hk⟩ := (ha.eventually (gt_mem_nhds (originalWordHeatTime_pos851 n))).exists
    obtain ⟨w,hw⟩ := (a k).property
    exact ⟨w,by rw [hw]; exact le_of_lt hk⟩
  choose w hw using h
  refine ⟨w,fun m => ?_⟩
  have ht : Tendsto originalWordHeatTime851 atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => 1/(1+(n:ℝ))) atTop (𝓝 0)
    simpa only [add_comm] using tendsto_one_div_add_atTop_nhds_zero_nat
  refine squeeze_zero' (Eventually.of_forall fun _ => apply_nonneg _ _) ?_ ht
  filter_upwards [eventually_ge_atTop m] with n hn
  exact (S.resolution.pieces.mono hn _).trans (hw n)

#print axioms XuGap.SelectedSector.Rapid
#print axioms XuGap.SelectedSector.Rapid.map
#print axioms XuGap.SelectedSector.Rapid.origin
#print axioms XuGap.SelectedSector.Rapid.motion
#print axioms XuGap.SelectedSector.Variations.rapid
end XuGap.SelectedSector
