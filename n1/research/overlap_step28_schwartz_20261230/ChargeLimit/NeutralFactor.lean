import ChargeLimit.NeutralSlots
import ChargeLimit.NeutralContractions

/-! Exact factorization of opposite bilinears even on their common
diagonal. The internal subtractions on the two halves remain. -/
noncomputable section
open Paper
open scoped Matrix
namespace ChargeLimit.Neutral
open ScalarMass (scalar moment pairsCount)
open Center (undo convertRaw delta)
open Contact (C weighted)
open Finite (IndexWindow MatrixZ letters)
open Sector (Homogeneous charge Degree)
variable {N : ℕ+} {j : ℕ} {X Y : Grassmann N} {p q : Component N}
  {β : ℝ} {κ : SU2 → ℝ} {U : GaugeField (N*2)} {u v : Bool}

lemma quiet (hu : v ≠ u) (hp : 2*chirality p = charge (.bilinear v)) :
    delta p (half N u) = 0 := by
  rw [half,map_smul,map_sum]
  suffices (∑ x : Lattice N, delta p (plainBilinear x u)) = 0 by rw [this,smul_zero]
  refine Finset.sum_eq_zero fun x _ => ?_
  simp only [plainBilinear,map_sum,map_smul]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun l _ =>
    Finset.sum_eq_zero fun a _ => ?_
  by_cases he : Finite.coefficient u i l = 0
  · change Finite.coefficient u i l • _ = _
    rw [he,zero_smul]
  obtain ⟨ha,hb⟩ := signs x i l a he
  rw [pair_delta _ _ _ (exclude hu ha hp) (exclude hu hb hp),smul_zero]

theorem separate (hu : v ≠ u) (U : GaugeField (N*2)) :
    undo N (half N u * half N v) = literal u U * literal v U := by
  rw [← subtract u,← subtract v]
  have h (x : Lattice N) :
      undo N (half N u * plainBilinear x v) = undo N (half N u) * undo N (plainBilinear x v) := by
    simp only [plainBilinear,Finset.mul_sum,mul_smul_comm,map_sum,map_smul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun a _ => ?_
    by_cases he : Finite.coefficient v i l = 0
    · simp only [Finite.coefficient,mul_smul_comm] at he
      rw [he,zero_smul,zero_smul]
    obtain ⟨ha,hb⟩ := signs x i l a he
    rw [pair (quiet hu ha) (quiet hu hb)]
  have e : half N v = (1/2:ℂ) • ∑ x : Lattice N, plainBilinear x v := rfl
  rw [e,mul_smul_comm,map_smul,map_smul,mul_smul_comm]
  simp only [Finset.mul_sum,map_sum,h]

end ChargeLimit.Neutral
