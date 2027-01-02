import SelectedSector.WaitingTimes
import SelectedSector.Bumps

/-! Positive ordered Euclidean positions, including the extra waits.
The support statement holds at every bump order. Adjacent smears
use disjoint open slabs before either physical limit. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open NativeSchwartz
variable {ι : Type} (h k : ℕ)

def Node.time (b : ℝ) (a : Node ι) := b + a.before + originalWordHeatTime851 h

def Node.next (b : ℝ) (a : Node ι) := a.time h b + originalWordHeatTime851 h + a.after

def Node.position (b : ℝ) (a : Node ι) : Momentum :=
  jointVector (a.time h b,a.y)

def Node.test (b : ℝ) (a : Node ι) : Insert ι :=
  let f := probe (a.position h b) (narrow (originalWordHeatTime_pos851 h) k)
  ⟨a.i,f.val,f.property.1⟩

def place : ℝ → List (Node ι) → List (Insert ι)
  | _, [] => []
  | b, a::l => a.test h k b :: place (a.next h b) l

def earlier (a b : Insert ι) : Prop :=
  ∀ x ∈ tsupport a.f, ∀ y ∈ tsupport b.f, x 0 < y 0

theorem Node.support (b : ℝ) (a : Node ι) {x : Momentum}
    (hx : x ∈ tsupport (a.test h k b).f) : b < x 0 ∧ x 0 < a.next h b := by
  have hu := probe_local (a.position h b) (originalWordHeatTime_pos851 h) k hx
  rw [Metric.mem_closedBall,dist_eq_norm] at hu
  have hm : |x 0 - a.time h b| ≤ originalWordHeatTime851 h / 8 :=
    (PiLp.norm_apply_le (x-a.position h b) 0).trans hu
  rw [abs_le] at hm
  have h₀ := originalWordHeatTime_pos851 h
  have hb := Nat.cast_nonneg (α:=ℝ) a.before
  have ha := Nat.cast_nonneg (α:=ℝ) a.after
  unfold Node.time at hm
  unfold Node.next Node.time
  constructor <;> linarith

theorem place.ordered (l : List (Node ι)) (b : ℝ) :
    (∀ a ∈ place h k b l, ∀ x ∈ tsupport a.f, b < x 0) ∧ (place h k b l).Pairwise earlier := by
  induction l generalizing b with
  | nil => simp [place]
  | cons a l ih =>
    obtain ⟨he,hp⟩ := ih (a.next h b)
    have ht : b ≤ a.next h b := by
      unfold Node.next Node.time
      linarith [originalWordHeatTime_pos851 h,Nat.cast_nonneg (α:=ℝ) a.before,
        Nat.cast_nonneg (α:=ℝ) a.after]
    rw [place,List.pairwise_cons]
    refine ⟨?_,fun d hd x hx y hy => (a.support h k b hx).2.trans (he d hd y hy),hp⟩
    intro d hd x hx
    rcases List.mem_cons.mp hd with rfl|hw
    · exact (a.support h k b hx).1
    · exact ht.trans_lt (he d hw x hx)

#print axioms XuGap.SelectedSector.Node.time
#print axioms XuGap.SelectedSector.Node.next
#print axioms XuGap.SelectedSector.Node.position
#print axioms XuGap.SelectedSector.Node.test
#print axioms XuGap.SelectedSector.place
#print axioms XuGap.SelectedSector.earlier
#print axioms XuGap.SelectedSector.Node.support
#print axioms XuGap.SelectedSector.place.ordered
end XuGap.SelectedSector
