import ChargeLimit.NeutralDegree
import ChargeLimit.CenterDeletion
import ChargeLimit.ScalarMean

/-! A single external strength has degree one, even for any graded
mixing. Both actual internal errors are then of degree at most two. -/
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

open Center (ext)
variable {Z : MatrixZ} {l : Fin 1 → Paper.Field} {y : Fin 1 → Lattice N}

theorem external (hz : Finite.Graded Z) (hl : (l 0).fermionic)
    (y : Fin 1 → Lattice N) (U : GaugeField (N*2)) :
    Degree 1 (ext Z l y U) := by
  have he : Sector.budget l = 1 := by
    rw [Sector.budget,Fin.sum_univ_one]
    generalize l 0 = b at *
    cases b <;> simp_all [Paper.Field.fermionic,Sector.cost]
  have h := Sector.graded_degree hz l y U
  rw [he] at h
  exact h.contracted (-1)

lemma directed (h : Degree 1 X) (r : Bool) (x : Lattice N) (α : Fin 4)
    (U : GaugeField (N*2)) : Degree 2 (Center.directedCross r x α U X) := by
  unfold Center.directedCross
  refine Degree.sum _ fun _ => Degree.sum _ fun _ => Degree.smul _ ?_
  unfold Center.fieldCross
  exact Degree.sum _ fun _ => (extra h _ _).smul _

theorem degrees (h : Degree 1 X) (β : ℝ) (x : Lattice N) (α : Fin 4)
    (U : GaugeField (N*2)) :
    Degree 2 (undo N (Center.linkCross x α U X)) ∧
    Degree 2 (undo N (Center.spinCross β x α U X)) := by
  have hs : Degree 1 (Center.spinCross β x α U X) := by
    unfold Center.spinCross
    refine Degree.sum _ fun _ => Degree.sum _ fun _ => Degree.smul _ ?_
    unfold Center.linearCross
    exact Degree.sum _ fun q => (contraction h q).smul _
  exact ⟨(((directed h false x α U).add (directed h true x α U)).smul (1/2)).contracted 1,
    hs.raise.contracted 1⟩

end ChargeLimit.Neutral
