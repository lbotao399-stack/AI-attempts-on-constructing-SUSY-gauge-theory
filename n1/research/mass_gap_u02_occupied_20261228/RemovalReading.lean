import XuGap.AppendingRows

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# A right deletion preserves finite realizability
-/

variable {r : XuGap.ActualU1FiniteRegulator}

def contracted (z : SourceRow r) (W : Family r) : Family r :=
  fun U => (W U).comp (remove (z U))

theorem density_append (W : Family r) (q : XuGap.ActualU1FiniteSourceRequest r)
    (z u : SourceRow r) :
    density r (contracted z W) (appendRow r q u) =
      (fun U => (z U ⬝ᵥ u U) * density r W q U -
        ∑ j, (z U ⬝ᵥ q.rows U j) * density r W (replaceSource r q u j) U) := by
  funext U
  change W U (remove (z U) (blade (Fin.snoc (q.rows U) (u U)))) = _
  rw [exterior_contact,map_sub,map_smul,smul_eq_mul,map_sum]
  simp only [map_smul,smul_eq_mul,density,replaceSource]

theorem FiniteReading.remove_row {W : Family r} (h : FiniteReading r W)
    {z : SourceRow r} (hz : Covered r z) : FiniteReading r (contracted z W) := by
  rintro ⟨k,f⟩ hq
  cases k with
  | zero =>
    have d : density r (contracted z W) ⟨0,f⟩ = (fun _ => 0) := by
      funext U
      change W U (remove (z U) (blade (f U))) = 0
      rw [blade_nil,remove_empty,map_zero]
    rw [d]
    exact .zero
  | succ k =>
    obtain ⟨q,u,i,t,g⟩ := split_append r k f hq
    rw [g,density_append]
    apply RawSum.sub ((h q i).multiply _ (covered_dot r t hz))
    exact RawSum.sum univ (fun j U =>
      (z U ⬝ᵥ q.rows U j) * density r W (replaceSource r q u j) U) fun j =>
      (h _ (covered_update r u q i t j)).multiply _ (covered_dot r (i j) hz)

theorem FiniteReading.plus {W F : Family r} (h : FiniteReading r W) (g : FiniteReading r F) :
    FiniteReading r (fun U => W U + F U) :=
  fun q d => RawSum.add (h q d) (g q d)

theorem FiniteReading.constant {W : Family r} (h : FiniteReading r W) (c : ℂ) :
    FiniteReading r (fun U => c • W U) :=
  fun q d => (h q d).scale c

#print axioms XuGap.OriginalMeasure.Occupied.density_append
#print axioms XuGap.OriginalMeasure.Occupied.FiniteReading.remove_row
#print axioms XuGap.OriginalMeasure.Occupied.FiniteReading.plus
#print axioms XuGap.OriginalMeasure.Occupied.FiniteReading.constant

end XuGap.OriginalMeasure.Occupied
