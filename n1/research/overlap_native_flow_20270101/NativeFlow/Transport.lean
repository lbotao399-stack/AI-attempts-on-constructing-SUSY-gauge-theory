import NativeFlow.Track

/-! Retained tests imply rotation of inverse paths and of the ordered level product. Physical scale factors are unchanged by rotation. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open VisibleFlow
namespace NativeFlow

variable {d : ℕ} {J : Label →ₗ[ℂ] Raw}
variable {tr : Trajectory} {s t i N r q : ℕ}
variable {w : Width} {R W : List (Layer Field d)} {A : Start d}

def Samples (R : List (Layer Field d)) : Prop := ∀ S ∈ R, layerTest S

theorem Samples.append (a : Samples R) (b : Samples W) : Samples (R ++ W) := by
  intro S e
  exact (List.mem_append.mp e).elim (a S) (b S)

theorem Samples.admits (a : Samples R) : Admissible R quarter :=
  fun _ e => (layer_iff _).mp (a _ e)

theorem Samples.turn (a : Samples R) {ι : Type} [Fintype ι] (x : Rows Field ι d) :
    flowing R ι (action quarter ι d x) = action quarter ι d (flowing R ι x) := by
  obtain ⟨U,h,b⟩ := route a.admits
  rw [b.up,h.up]

theorem Samples.inverse (a : Samples R) {ι : Type} [Fintype ι] (x : Rows Field ι d) :
    (path ι R).symm (action quarter ι d x) = action quarter ι d ((path ι R).symm x) := by
  obtain ⟨U,h,b⟩ := route a.admits
  rw [b.2.2 ι]
  apply (path ι U).injective
  rw [LinearEquiv.apply_symm_apply,h.travel,LinearEquiv.apply_symm_apply]

theorem pure_turn (u : startTest A) {v : Label} (p : WeightTurn.PureWeight d v) :
    asRows d (A.e d (lQuarter v)) = action quarter Unit d (asRows d (A.e d v)) := by
  let h := (start_iff A).mp u
  have k {z : Label} (b : WeightTurn.PureWeight d z) :
      A.e d z = (adjust A h).e d z :=
    ((adjust A h).unique (regular A h) le_rfl _ _).mp
      ((same_match A h b _).mp ((only_fit A h b _).mpr rfl))
  rw [k p.phase,k p,← (adjust A h).pure 1 p.phase,← (adjust A h).pure 1 p,
    anchor_turn,(adjust A h).E_turn (regular A h)]

end NativeFlow

#print axioms NativeFlow.Samples.append
#print axioms NativeFlow.Samples.admits
#print axioms NativeFlow.Samples.turn
#print axioms NativeFlow.Samples.inverse
#print axioms NativeFlow.pure_turn
