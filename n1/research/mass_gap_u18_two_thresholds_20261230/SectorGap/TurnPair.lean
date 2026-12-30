import SectorGap.TurnLimit
import SectorGap.TurnShift

/-!
# Two-point continuation at unequal scales

Take the right-wedge limit with both absolute positions fixed. After
moving the two tests together, the expansion is needed only at the
first point zero and the second point a positive spatial distance away.
-/

noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex Matrix Set GoT GoT.Theory LatticeGap Recon
open Recon.Fixed hiding op

namespace SectorGap.Turn

variable {T : Theory} {n : ℕ}

def back (T : Theory) (V : T.L) := T.rot (bz (-quarter),bz (-quarter)) V

def reading (T : Theory) (V W : T.L) (u v : ℝ) (m : ℕ) : ℂ :=
  ⟪(T.Ω : T.H), (T.field (back T V) (shifted u u m)
    (T.field (back T W) (shifted u v m) T.Ω) : T.H)⟫_ℂ

theorem two_strict {u v : ℝ} (h : u < v) : StrictMono ![u,v] := by
  intro i j e
  have i0 : i = 0 := by apply Fin.ext; change i.val = 0; omega
  have j1 : j = 1 := by apply Fin.ext; change j.val = 1; omega
  subst i j
  exact h

theorem clock_eq (u v : ℝ) : clock ∘ ![u,v] = ![clock u,clock v] := by
  funext j
  fin_cases j <;> rfl

theorem pair (sw : StripWord) (sf : StripFacts) (hT : Operators T)
    (hL : LabelSpaces T) (hR : LabelRotations T)
    (cr : ∀ s : ℝ, ∀ f : Fin 2 → Test, Carried s f (fun j => GoT.pb (bz s) (f j)))
    (V W : T.L) :
    ∃ F, Continues T ![V,W] F ∧ ∀ u v : ℝ, u < v →
      Tendsto (reading T V W u v) atTop (𝓝 (F (euclid ![clock u,clock v]))) := by
  obtain ⟨F,b,c⟩ := at_axis sw sf hT hL hR cr ![V,W]
  refine ⟨F,b,fun u v e => ?_⟩
  have l := c ![u,v] (two_strict e)
  rw [clock_eq] at l
  refine l.congr fun m => ?_
  exact (moved_pair hT.fields (back T V) (back T W) (space u)
    (Profiles.test m (space u)) (Profiles.test m (space v))).symm

theorem back_mem (hR : LabelRotations T) {V : T.L} (hV : V ∈ T.dim 6) :
    back T V ∈ T.dim 6 := hR.rot_dim _ _ _ hV

end SectorGap.Turn

#print axioms SectorGap.Turn.two_strict
#print axioms SectorGap.Turn.clock_eq
#print axioms SectorGap.Turn.pair
#print axioms SectorGap.Turn.back_mem
