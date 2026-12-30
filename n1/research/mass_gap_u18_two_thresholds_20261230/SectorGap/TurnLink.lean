import SectorGap.TurnPair
import Recon.Proof.LorentzFixed

/-!
# The two-point value for any given continuation

The strip identity constructs one analytic function. Tube uniqueness
identifies it with the input function on the entire open chamber.
-/

noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex Matrix Set GoT GoT.Theory LatticeGap Recon
open Recon.Fixed hiding op

namespace SectorGap.Turn

variable {T : Theory} {n : ℕ}

theorem at_pair (hT : Operators T) (hL : LabelSpaces T) (hR : LabelRotations T)
    (V W : T.L) {Y : (Fin 2 → Fin 4 → ℂ) → ℂ} (hy : Continues T ![V,W] Y)
    {u v : ℝ} (lt : u < v) :
    Tendsto (reading T V W u v) atTop (𝓝 (Y (euclid ![clock u,clock v]))) := by
  obtain ⟨F,hF,t⟩ := pair stripWord stripFacts hT hL hR (fun s f => carried_real s f) V W
  have inside := axis_mem (two_strict lt)
  rw [clock_eq] at inside
  rw [← LatticeGap.continues_unique hF hy inside]
  exact t u v lt

end SectorGap.Turn

#print axioms SectorGap.Turn.at_pair
