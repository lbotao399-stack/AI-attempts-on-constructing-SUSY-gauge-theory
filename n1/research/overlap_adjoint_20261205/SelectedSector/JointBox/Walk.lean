import JointBox.Restrict

/-! Every partial straight path belongs to the containing box when its two endpoint patches do. Adding L steps moves a fine center to the neighboring coarse center. -/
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

open ActualReplicaStraight851 (straightEnd straightEnd_succ)
open ActualRepairCompatiblePair851 (fineCenter fineCenterStraightEnd)

def walk (o : Offset) (i : Fin 4) (k : ℕ) : Offset :=
  fun j => o j + if j = i then k else 0

theorem start (o : Offset) (i : Fin 4) : walk o i 0 = o := by
  funext j
  simp [walk]

theorem comm (o : Offset) (i j : Fin 4) (k : ℕ) :
    walk (walk o i k) j k = walk (walk o j k) i k := by
  funext t
  simp only [walk,add_right_comm (o t)]

theorem earlier {o : Offset} {i : Fin 4} {j k : ℕ} (h : fits q (walk o i k))
    (hj : j ≤ k) : fits q (walk o i j) := by
  intro t
  specialize h t
  by_cases e : t = i <;> simp [walk,e] at h ⊢ <;> omega

theorem advance_center (o : Offset) (i : Fin 4) (k : ℕ) :
    center b (walk o i k) = straightEnd (center b o) i k := by
  induction k with
  | zero => rw [start]; rfl
  | succ k ih =>
    rw [straightEnd_succ,← ih]
    have e : (fun t => (walk o i (k+1) t:ℤ)) =
        (fun t => (walk o i k t:ℤ)) + actualOldRawPatchUnit432 i := by
      funext t
      by_cases h : t = i <;> simp [walk,h,actualOldRawPatchUnit432]
      omega
    rw [center,e,LiteralPatch.edge]
    rfl

theorem shifted {m L : ℕ} [NeZero m] (hL : 0 < L) (hn : n = L*m)
    {o : Offset} {y : Site m} (hc : center b o = fineCenter L hL hn y) (i : Fin 4) :
    center b (walk o i L) = fineCenter L hL hn (advance y i) := by
  rw [advance_center,hc,fineCenterStraightEnd]

end
end XuGap.JointBox
#print axioms XuGap.JointBox.walk
#print axioms XuGap.JointBox.start
#print axioms XuGap.JointBox.comm
#print axioms XuGap.JointBox.earlier
#print axioms XuGap.JointBox.advance_center
#print axioms XuGap.JointBox.shifted
