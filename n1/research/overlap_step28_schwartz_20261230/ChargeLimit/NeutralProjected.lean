import ChargeLimit.NeutralEstimate
import ChargeLimit.ShellResponse

/-! Arbitrary chiral mixtures and either projection, with the same
finite constant. Only parity is used in estimating the external row. -/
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

open Center (product ext read selectPart)
open ScalarMass (Priced)
open Cross (Far Small linkCost)
open Separated (L S L_nonneg S_nonneg)
open Tail (ray)
variable {t : ℝ} {Z : MatrixZ} {l : Fin 1 → Paper.Field} {y : Fin 1 → Lattice N}
  {x : Lattice N} {m : ℕ}

open Separated (choose response)

lemma rotated (hz : Finite.Graded Z) : Finite.Graded (Finite.rotate Z) := by
  intro i j h
  rw [show Finite.rotate Z i j = Z i j * Finite.phase j from rfl,hz i j h,zero_mul]

theorem selected (hz : Finite.Graded Z) (hl : (l 0).fermionic)
    (β : ℝ) (hc : IsCutoff κ) (hw : IndexWindow N κ) (hf : Far x y m)
    (hm : 0 < m) (α : Fin 4) (e : Option Bool) :
    Small β κ (product (ext Z l y) (choose e (Center.link β hc x α)))
      (Curvature.cost N β κ * L α Z l * ray m) ∧
    Small β κ (product (ext Z l y) (choose e (Center.spin β x α)))
      (Curvature.cost N β κ * S α β Z l * ray m) := by
  cases e with
  | none => exact rows hz hl β hc hw hf hm α
  | some f =>
    have hy : Function.Injective y := fun _ _ _ => Subsingleton.elim _ _
    obtain ⟨ha,hb⟩ := rows hz hl β hc hw hf hm α
    obtain ⟨ha',hb'⟩ := rows (rotated hz) hl β hc hw hf hm α
    rw [L,Separated.rotate_total] at ha'
    rw [S,Separated.rotate_total] at hb'
    exact ⟨Separated.project hw hy (Center.odd_link β hc x α) ha ha' f,
      Separated.project hw hy (Center.odd_spin β x α) hb hb' f⟩

end ChargeLimit.Neutral
