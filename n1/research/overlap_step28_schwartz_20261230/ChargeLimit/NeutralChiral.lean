import ChargeLimit.SusceptibilityValue
import ChargeLimit.SectorWeight
import ChargeLimit.ContactDoublet

/-! Split the centered scalar into its two charged halves. Use the
same fields and subtractions as the original signed lattice integral. -/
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

def half (N : ℕ+) (u : Bool) :=
  (1/2:ℂ) • ∑ x : Lattice N, plainBilinear x u

def literal (u : Bool) (U : GaugeField (N*2)) :=
  (1/2:ℂ) • ∑ x : Lattice N, latticeField x U (.bilinear u)

lemma split_scalar (N : ℕ+) : scalar N = half N true + half N false := by
  rw [ScalarMass.plain,Finset.sum_add_distrib,smul_add]
  rfl

lemma charged (N : ℕ+) (u : Bool) : Homogeneous (charge (.bilinear u)) (half N u) := by
  intro t
  have h (x : Lattice N) : Paper.subst (siteRotation t) (plainBilinear x u) =
      Sector.phase t (charge (.bilinear u)) • plainBilinear x u :=
    Sector.letter t x (1 : GaugeField (N*2)) (.bilinear u)
  rw [half,map_smul,map_sum,smul_comm (Sector.phase _ _)]
  simp only [h,Finset.smul_sum]

theorem subtract (u : Bool) (U : GaugeField (N*2)) :
    undo N (half N u) = literal u U := by
  rw [half,literal,map_smul,map_sum,undo,Contact.wick_one]
  apply congrArg ((1/2:ℂ) • ·)
  refine Finset.sum_congr rfl fun x _ => ?_
  have h := Contact.complete_single 1 U (x,.bilinear u)
  simp [Contact.complete,Finite.rawWord,Finite.raw,Matrix.one_apply,ite_smul,
    Contact.identity_mixed] at h
  exact h

end ChargeLimit.Neutral
