import JointBox.Step

/-! At each step of the line the starts remain injective. Summing over the full small box charges at most k times the containing link sum. -/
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

theorem layer (i : Fin 4) :
    (∑ x : Box p, edge R b U g (insertAt ho x) i) ≤ links R b U g := by
  refine (inject _ (distinct ho) (fun x => edge R b U g x i)
    (fun x => edge_nonneg _ _ _ _ x i)).trans ?_
  exact Finset.sum_le_sum fun x _ => Finset.single_le_sum
    (fun j _ => edge_nonneg R b U g x j) (Finset.mem_univ i)

theorem line_sum (ht : fits q (walk o i k)) :
    (∑ x, lineCost R b U ho g x ht) ≤ (k:ℝ) * links R b U g := by
  induction k with
  | zero =>
    have eq (x : Box p) : insertAt ht x = insertAt ho x := by
      funext j
      apply Fin.ext
      simp [insertAt,start]
    simp [lineCost,eq,signedTransport,← relative,AxialCopies.unit_chord]
  | succ k ih =>
    refine (Finset.sum_le_sum fun x _ => more R b U ho g ht x).trans ?_
    rw [Finset.sum_add_distrib,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add (ih (earlier ht (Nat.le_succ k))) (layer R b U _ g i)

theorem straight {L J : ℕ} [NeZero L] (hJ : 0 < J)
    (g : Box ((2*actualOldNativeT0Radius432 L J+1)+q) → SU2)
    (ht : fits q (walk o i L)) :
    (L:ℝ)^4 * (∑ t, actualOldBoxPushWeight432 (actualOldNativeT0BondDecode432 L J) t *
      lineCost R b U ho g t.val ht) ≤ (L:ℝ) * links R b U g := by
  refine (endpoint hJ (fun x => lineCost R b U ho g x ht) ?_).trans
    (line_sum R b U ho g ht)
  intro x
  rw [lineCost,← relative]
  exact Real.sqrt_nonneg _

end
end XuGap.JointBox
#print axioms XuGap.JointBox.layer
#print axioms XuGap.JointBox.line_sum
#print axioms XuGap.JointBox.straight
