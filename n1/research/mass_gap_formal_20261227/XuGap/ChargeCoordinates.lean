import XuGap.ChargeJets
import XuGap.Resolution

/-!
# The same block in the coordinates used by the transfer estimate

Keep the ordered tuple of all tensor terms. The time derivative
and Lebesgue measure are transported by the same linear equivalence.
-/
noncomputable section
open Filter Topology Set
open scoped ContDiff ENat
namespace XuGap

open MeasureTheory

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem coordinates_line {g : Momentum → Y} {b : Y} {x : Spacetime}
    (h : HasLineDerivAt ℝ g b (coordinates.symm x) (axis 0)) :
    HasLineDerivAt ℝ (fun z => g (coordinates.symm z)) b x (coordinates (axis 0)) := by
  unfold HasLineDerivAt at *
  simpa only [map_add,map_smul,ContinuousLinearEquiv.symm_apply_apply] using h

theorem coordinates_int (g : Momentum → Y) :
    (∫ x, g (coordinates.symm x)) = ∫ x, g x :=
  ((EuclideanSpace.volume_preserving_measurableEquiv (Fin 4)).symm _).integral_comp' g

def Profiles.inCoordinates (f : Profiles Momentum (axis 0)) :
    Profiles Spacetime (coordinates (axis 0)) where
  f n x := f.f n (coordinates.symm x)
  cont n := (f.cont n).comp coordinates.symm.continuous
  supp n := (f.supp n).comp_homeomorph coordinates.symm.toHomeomorph
  diff n x := coordinates_line (f.diff n (coordinates.symm x))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {r M h : ℝ} {U : Momentum → H →L[ℂ] H}

omit [CompleteSpace H] in
theorem translated_coordinates (hu : TranslatedBlock (axis 0) r M h U) :
    TranslatedBlock (coordinates (axis 0)) r M h (fun z => U (coordinates.symm z)) := by
  obtain ⟨hc,hn,A,B,a,b,ha,hb,hg,hd⟩ := hu
  exact ⟨hc.comp coordinates.symm.continuous,fun _ => hn _,A,B,a,b,ha,hb,hg,
    fun _ => coordinates_line (hd _)⟩

omit [CompleteSpace H] in
theorem smear_coordinates (r : ℝ) (f : Profiles Momentum (axis 0)) (U : Momentum → H →L[ℂ] H) :
    smear volume r (f.inCoordinates.f 0) (fun z => U (coordinates.symm z)) =
      smear volume r (f.f 0) U := by
  exact congrArg (fun z : H →L[ℂ] H => ((r^4 : ℝ) : ℂ) • z)
    (coordinates_int (fun x => f.f 0 x • U x))

omit [CompleteSpace H] in
theorem physical_charge_block (j : HookIdx) (U : TripleIndex → Momentum → H →L[ℂ] H)
    (hu : ∀ p x, ‖U p x‖ ≤ M)
    (ht : 0 < h → ∀ p, TranslatedBlock (axis 0) r M h (U p)) :
    ChargeBlock (chargeCost j) r M h
      (∑ p, smear volume r ((chargeProfile j p).f 0) (U p)) := by
  let e := (Fintype.equivFin TripleIndex).symm
  refine ⟨_,coordinates (axis 0),fun t => (chargeProfile j (e t)).inCoordinates,
    fun t x => U (e t) (coordinates.symm x),?_,?_,fun _ _ => hu _ _,
    fun hh _ => translated_coordinates (ht hh _)⟩
  · symm
    refine Eq.trans ?_ (e.sum_comp (fun p => smear volume r ((chargeProfile j p).f 0) (U p)))
    exact Finset.sum_congr rfl fun _ _ => smear_coordinates _ _ _
  · intro k
    apply le_of_eq
    refine Eq.trans ?_ (e.sum_comp (fun p => ∫ x, ‖(chargeProfile j p).f k x‖))
    exact Finset.sum_congr rfl fun t _ =>
      coordinates_int (fun x => ‖(chargeProfile j (e t)).f k x‖)

#print axioms XuGap.coordinates_line
#print axioms XuGap.coordinates_int
#print axioms XuGap.translated_coordinates
#print axioms XuGap.smear_coordinates
#print axioms XuGap.physical_charge_block

end XuGap
