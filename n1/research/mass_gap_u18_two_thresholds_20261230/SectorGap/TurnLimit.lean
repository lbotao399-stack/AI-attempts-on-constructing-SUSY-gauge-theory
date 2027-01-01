import SectorGap.TurnWord
import SectorGap.TurnGeometry
import SectorGap.TurnBumps
import LatticeGap.Checks.Tube

/-!
# Reading one and the same kernel on the time axis

The support restriction is eventual for each fixed ordered tuple.
The continued word used in the proof is independent of the positions.
-/

noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex Matrix Set GoT GoT.Theory LatticeGap Recon
open Recon.Fixed hiding op

namespace SectorGap.Turn

variable {T : Theory} {n : ℕ}

theorem axis_mem {a : Fin n → ℝ} (h : StrictMono a) :
    euclid (clock ∘ a) ∈ tube n := by
  apply euclid_mem
  intro i j ij
  simpa [clock,EuclideanSpace.single_apply] using h ij

theorem evaluate {a : Fin n → ℝ} (h : StrictMono a)
    {W : (Fin n → Fin 4 → ℂ) → ℂ} (c : ContinuousOn W (tube n)) :
    Tendsto (fun m => ∫ y : Fin n → E4, (∏ j, Profiles.test m (space (a j)) (y j)) *
      W (boost y)) atTop (𝓝 (W (euclid (clock ∘ a)))) := by
  let x := space ∘ a
  have mem : boost x ∈ tube n := (boost_axis a).symm ▸ axis_mem h
  have hg : ∀ᶠ y in 𝓝 x, ContinuousAt (W ∘ boost) y := by
    filter_upwards [boost_cont.continuousAt.preimage_mem_nhds (tube_open.mem_nhds mem)] with y hy
    exact (c.continuousAt (tube_open.mem_nhds hy)).comp boost_cont.continuousAt
  rw [← boost_axis]
  exact Profiles.near hg

theorem at_axis (sw : StripWord) (sf : StripFacts) (hT : Operators T)
    (hL : LabelSpaces T) (hR : LabelRotations T)
    (cr : ∀ s : ℝ, ∀ f : Fin n → Test, Carried s f (fun j => GoT.pb (bz s) (f j)))
    (V : Fin n → T.L) :
    ∃ W, Continues T V W ∧ ∀ a : Fin n → ℝ, StrictMono a →
      Tendsto (fun m => ⟪(T.Ω : T.H),
        (wd T (turn (T := T) (-quarter) V) (Profiles.test m ∘ (space ∘ a)) : T.H)⟫_ℂ)
        atTop (𝓝 (W (euclid (clock ∘ a)))) := by
  obtain ⟨W,c,b⟩ := continued sw sf hT hL hR cr V
  refine ⟨W,c,fun a h => (evaluate h c.1.continuousOn).congr' ?_⟩
  filter_upwards [wedge h] with m hm
  exact b _ hm quarter quarter_mem

end SectorGap.Turn

#print axioms SectorGap.Turn.axis_mem
#print axioms SectorGap.Turn.evaluate
#print axioms SectorGap.Turn.at_axis
