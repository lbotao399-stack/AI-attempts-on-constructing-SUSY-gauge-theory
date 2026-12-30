import PairedWords.Neighbours
import PairedWords.MovingForms

/-! Common control for moving samples from bounds for each fixed word in the enlarged supports. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.ChargeWitness
variable {tr : Trajectory} {k : ℕ}
variable {D : Notes tr} {i : ℕ} {μ : Fin 4} {δ : ℝ} {p q u v w : Word} {A : Set Label}

variable {V : Fin k → Label} {f : Fin k → Test} {v : ℕ → E4}

def MovingBound (D : Notes tr) (i : ℕ) (δ : ℝ) (w : Word) (v : ℕ → E4) : Prop :=
  ∀ w', NearList δ w w' → ∃ C : ℝ, ∀ᶠ N in atTop, ‖wordO D.R D.z i N (shiftList (v N) w')‖ ≤ C

theorem supported_list (hw : Inside tr i δ (wordAt V f))
    {g : Fin k → Test} (hg : ∀ j, g j ∈ supportSpace f δ j) :
    NearList δ (wordAt V f) (wordAt V g) := by
  have hm (j : Fin k) : tsupport (g j) ⊆ region (f j) (δ/4) :=
    (supp_iff (region_compact (compact_support hw (mem_at V f j)) _).isClosed _).mp (hg j)
  rw [NearList,wordAt,wordAt,List.forall₂_iff_get]
  refine ⟨by simp,fun j e1 e2 => ?_⟩
  rw [List.get_ofFn,List.get_ofFn]
  exact ⟨rfl,hm _⟩

theorem moving_control (h : Conventions D) (hz : ScalarContinuous D i A)
    (b : MovingBound D i δ (wordAt V f) v) (hv : ∀ j, V j ∈ A)
    (hw : Inside tr i δ (wordAt V f)) :
    CommonControl (supportSpace f δ) (fun N => moving h i N V (v N)) := by
  refine fixed_control (fun _ => supp_closed _)
    (fun N => moving_cont h i N V (fun j => hz N _ (hv j)) _) ?_
  intro g hg
  simp only [moving_at]
  exact b _ (supported_list hw hg)

#print axioms PairedWords.MovingBound
#print axioms PairedWords.supported_list
#print axioms PairedWords.moving_control

end PairedWords
end
