import JointBox.Walk

/-! The k-th point on the straight line is the same lifted label in the k-th shifted patch. A successor reads exactly one physical positive link. -/
namespace XuGap.JointBox
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
open ActualNativeCanonicalLiftPath851 ActualOldReverseRawTaggedPredictor432
open ActualNativeSignedPathStokes948 (signedTransport stepUnit)
open ActualNativePathEdit948 (signedTransport_append)
open ActualNativeCurvatureChord851 (chord)
open ActualU1GaugeAdmissionU01 (plaquetteGroup)
open AxialSupply (Box lift site room up rise stay)
open PatchPaths (edge links edge_nonneg links_nonneg)
open AxialCopies (distance relative left_iso right_iso)
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open scoped Classical
variable {p q : ℕ}
variable {n : ℕ} [NeZero n] (R : ℕ) (b : Site n) (U : Config n)
variable {o : Offset} (ho : fits q o) (g : Box (p+q) → SU2)
    {i : Fin 4} {k : ℕ}

variable (hk : fits q (walk o i (k+1)))

include hk in
theorem open_edge (x : Box p) :
    room (insertAt (earlier hk (Nat.le_succ k)) x) i := by
  have h := hk i
  simp only [walk,if_true] at h
  simp only [room,insertAt,walk,if_true]
  omega

theorem next_label (x : Box p) :
    insertAt hk x = up (insertAt (earlier hk (Nat.le_succ k)) x) i := by
  funext j
  apply Fin.ext
  by_cases e : j = i
  · subst j
    rw [rise (open_edge hk x)]
    simp only [insertAt,walk,if_true]
    omega
  rw [stay _ e]
  simp [insertAt,walk,e]

theorem position (x : Box p) (ht : fits q (walk o i k)) :
    endSigned (site R b (insertAt ho x)) (List.replicate k (.inl i)) =
      site R b (insertAt ht x) := by
  rw [centers,centers,advance_center,site,LiteralPatch.commute]
  rfl

def lineCost (x : Box p) (ht : fits q (walk o i k)) :=
  distance (g (insertAt ho x) * signedTransport U (site R b (insertAt ho x))
    (List.replicate k (.inl i))) (g (insertAt ht x))

theorem more (x : Box p) :
    lineCost R b U ho g x hk ≤ lineCost R b U ho g x (earlier hk (Nat.le_succ k)) +
      edge R b U g (insertAt (earlier hk (Nat.le_succ k)) x) i := by
  rw [lineCost,lineCost,List.replicate_succ',signedTransport_append,position R b ho x
    (earlier hk (Nat.le_succ k)),next_label hk,edge,if_pos (open_edge hk x)]
  simp only [signedTransport,stepUnit,mul_one,← mul_assoc]
  refine (AxialCopies.triangle _ (g (insertAt (earlier hk (Nat.le_succ k)) x) *
    U (site R b (insertAt (earlier hk (Nat.le_succ k)) x),i)) _).trans ?_
  rw [right_iso]

end
end XuGap.JointBox
#print axioms XuGap.JointBox.open_edge
#print axioms XuGap.JointBox.next_label
#print axioms XuGap.JointBox.position
#print axioms XuGap.JointBox.lineCost
#print axioms XuGap.JointBox.more
