import ChargeLimit.SusceptibilityState
import ChargeLimit.SusceptibilityWick
import ChargeLimit.ContactAnomaly

/-! The axial window kills every odd centered power, before taking
any infinite-volume limit. Repeated sites are included in the powers. -/
noncomputable section
open Paper
open scoped Matrix
namespace ChargeLimit.Susceptibility
open ScalarMass (scalar moment pairsCount)
open Center (undo convertRaw delta append)
open Contact (C turn)
variable {N : ℕ+} {j : ℕ} {X : Grassmann N} {p q : Component N}

open ScalarMass (mean)
open Finite (IndexWindow)
variable {κ : SU2 → ℝ} {β : ℝ}

lemma turn_scalar (N : ℕ+) : turn N (scalar N) = -scalar N := by
  have h (x : Lattice N) (u : Bool) : turn N (plainBilinear x u) = -plainBilinear x u :=
    quarter_bilinear x u
  rw [ScalarMass.plain]
  simp only [map_smul,map_sum,map_add,h,← neg_add,Finset.sum_neg_distrib,smul_neg]

lemma spin (N : ℕ+) (j : ℕ) :
    Contact.rotateLiteral N (wickPower N j) = ((-1:ℂ)^j) • wickPower N j := by
  change undo N (turn N (convertRaw N (wickPower N j))) = _
  have he : turn N (scalar N ^ j) = ((-1:ℂ)^j) • scalar N ^ j := by
    rw [map_pow,turn_scalar,← neg_one_smul ℂ (scalar N),smul_pow]
  rw [wickPower,Center.invert,he,map_smul]

theorem vanish (β : ℝ) (hc : IsCutoff κ) (hw : IndexWindow N κ) (hj : Odd j) :
    state N β hc (wickPower N j) = 0 := by
  have h : state N β hc (Contact.rotateLiteral N (wickPower N j)) =
      state N β hc (wickPower N j) :=
    congrArg (· / latticeIntegral (N:=N) β κ (fun _ => 1))
      (Contact.integral_invariant hw β (fun _ => wickPower N j))
  rw [spin,hj.neg_one_pow,neg_one_smul,map_neg] at h
  exact neg_eq_self.mp h

end ChargeLimit.Susceptibility
