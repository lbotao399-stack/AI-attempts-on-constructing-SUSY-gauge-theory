import OriginalActualRepairPathCompatibility851

/-! Original physical sorted plaquette chord bound extends to the
positive-axis ordered pairs used by axial Stokes. Reversing the axis
order inverts the very same physical based plaquette; repeated axes
give the identity. No additional physical seed is introduced. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualRepairPathCompatibility851 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeQuaternionChord851
variable {n:ℕ}[NeZero n]

theorem actualOldNativePlaquetteSwap432(U:Config n)(x:Site n)(i j:Fin 4):
    plaquetteGroup U x j i=(plaquetteGroup U x i j)⁻¹:=by
  unfold plaquetteGroup
  group

theorem actualOldNativePlaquetteRepeated432(U:Config n)(x:Site n)(i:Fin 4):
    plaquetteGroup U x i i=1:=by
  unfold plaquetteGroup
  group

theorem actualOldNativeOrderedPlaquetteChord432(U:Config n)(x:Site n)(T:ℝ)(hT:0≤T)
    (h:∀i j:Fin 4,i<j→chord (plaquetteGroup U x i j)≤T):
    ∀i j:Fin 4,chord (plaquetteGroup U x i j)≤T:=by
  intro i j
  rcases lt_trichotomy i j with hij|hij|hij
  · exact h i j hij
  · subst j
    rw [actualOldNativePlaquetteRepeated432]
    have hz:chord (1:SU2)=0:=by rw [←chordEuclidean,sub_self,norm_zero]
    simpa only [hz] using hT
  · rw [actualOldNativePlaquetteSwap432 U x j i,chordInv]
    exact h j i hij

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOrderedPlaquetteChord432
