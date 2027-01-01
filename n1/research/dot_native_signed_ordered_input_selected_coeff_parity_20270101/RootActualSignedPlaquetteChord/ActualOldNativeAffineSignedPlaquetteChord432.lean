import ActualOldNativeAffineSignedWeakGauge432
import OriginalActualRepairPathCompatibility851

/-! Exact group chord of the original actual native signed field.
Negative axes use the true lower physical corner, not the signed
anchor alone. The four orientations are related by exact inversion
and cyclic conjugation. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeAdditiveAxialCurl851
  XuGap.ActualRepairPathCompatibility851
noncomputable section
variable {n:ℕ}[NeZero n]

def actualOldNativeAffineSignedLower432 (h:ActualOldNativeAffineChannel432)
    (x:Site n)(i j:Fin 4):Site n:=
  let y:=actualOldNativeAffineSignedSite432 h x
  let yi:=if h.2 i then y else retreat y (h.1 i)
  if h.2 j then yi else retreat yi (h.1 j)

theorem actualOldNativeAffinePlaquetteSwapChord432(U:Config n)(x:Site n)(i j:Fin 4):
    chord (plaquetteGroup U x j i)=chord (plaquetteGroup U x i j):=by
  have h:plaquetteGroup U x j i=(plaquetteGroup U x i j)⁻¹:=by
    unfold plaquetteGroup
    group
  rw [h,chordInv]

theorem actualOldNativeAffineSignedPlaquetteChord432 (h:ActualOldNativeAffineChannel432)
    (U:Config n)(x:Site n)(i j:Fin 4):
    chord (plaquetteGroup (actualOldNativeAffineSignedField432 U h) x i j)=
    chord (plaquetteGroup U (actualOldNativeAffineSignedLower432 h x i j) (h.1 i) (h.1 j)):=by
  let y:=actualOldNativeAffineSignedSite432 h x
  by_cases hi:h.2 i=true <;> by_cases hj:h.2 j=true
  · simp only [plaquetteGroup,actualOldNativeAffineSignedField432,actualOldNativeAffineSignedStored432,
      actualOldNativeAffineSignedLower432,actualOldNativeAffineSignedSiteAdvance432,hi,hj,if_true]
  · have hj0:h.2 j=false:=Bool.eq_false_iff.mpr hj
    let z:=retreat y (h.1 j)
    have zy:advance z (h.1 j)=y:=advance_retreat _ _
    have zyi:advance (advance z (h.1 i)) (h.1 j)=advance y (h.1 i):=by
      rw [advance_comm,zy]
    change chord (plaquetteGroup (actualOldNativeAffineSignedField432 U h) x i j)=
      chord (plaquetteGroup U (actualOldNativeAffineSignedLower432 h x i j) (h.1 i) (h.1 j))
    have he:plaquetteGroup (actualOldNativeAffineSignedField432 U h) x i j=
        (U (z,h.1 j))⁻¹*(plaquetteGroup U z (h.1 i) (h.1 j))⁻¹*U (z,h.1 j):=by
      unfold plaquetteGroup actualOldNativeAffineSignedField432 actualOldNativeAffineSignedStored432
      simp only [actualOldNativeAffineSignedSiteAdvance432,hi,hj0,if_true,if_false,Bool.false_eq_true,
        inv_inv,←advance_retreat_comm]
      change U (y,h.1 i)*(U (advance z (h.1 i),h.1 j))⁻¹*
          (U (z,h.1 i))⁻¹*U (z,h.1 j)=_
      rw [zy]
      group
    rw [he]
    simp only [actualOldNativeAffineSignedLower432,hi,hj0,if_true,if_false,Bool.false_eq_true]
    change chord _=chord (plaquetteGroup U z (h.1 i) (h.1 j))
    simpa only [inv_inv,chordInv] using chordConj (plaquetteGroup U z (h.1 i) (h.1 j))⁻¹ (U (z,h.1 j))⁻¹
  · have hi0:h.2 i=false:=Bool.eq_false_iff.mpr hi
    let z:=retreat y (h.1 i)
    have zy:advance z (h.1 i)=y:=advance_retreat _ _
    have zyj:advance (advance z (h.1 j)) (h.1 i)=advance y (h.1 j):=by
      rw [advance_comm,zy]
    have he:plaquetteGroup (actualOldNativeAffineSignedField432 U h) x i j=
        (U (z,h.1 i))⁻¹*(plaquetteGroup U z (h.1 i) (h.1 j))⁻¹*U (z,h.1 i):=by
      unfold plaquetteGroup actualOldNativeAffineSignedField432 actualOldNativeAffineSignedStored432
      simp only [actualOldNativeAffineSignedSiteAdvance432,hi0,hj,if_true,if_false,Bool.false_eq_true,
        inv_inv,←advance_retreat_comm]
      change (U (z,h.1 i))⁻¹*U (z,h.1 j)*
          U (advance z (h.1 j),h.1 i)*(U (y,h.1 j))⁻¹=_
      rw [zy]
      group
    rw [he]
    simp only [actualOldNativeAffineSignedLower432,hi0,hj,if_true,if_false,Bool.false_eq_true]
    change chord _=chord (plaquetteGroup U z (h.1 i) (h.1 j))
    simpa only [inv_inv,chordInv] using chordConj (plaquetteGroup U z (h.1 i) (h.1 j))⁻¹ (U (z,h.1 i))⁻¹
  · have hi0:h.2 i=false:=Bool.eq_false_iff.mpr hi
    have hj0:h.2 j=false:=Bool.eq_false_iff.mpr hj
    let z:=retreat (retreat y (h.1 i)) (h.1 j)
    have zyi:advance z (h.1 j)=retreat y (h.1 i):=advance_retreat _ _
    have zyj:advance z (h.1 i)=retreat y (h.1 j):=by
      dsimp [z]
      rw [retreat_comm,advance_retreat]
    let a:=U (z,h.1 i)*U (advance z (h.1 i),h.1 j)
    have he:plaquetteGroup (actualOldNativeAffineSignedField432 U h) x i j=
        a⁻¹*(plaquetteGroup U z (h.1 i) (h.1 j))*a:=by
      unfold plaquetteGroup actualOldNativeAffineSignedField432 actualOldNativeAffineSignedStored432
      simp only [actualOldNativeAffineSignedSiteAdvance432,hi0,hj0,if_false,Bool.false_eq_true,inv_inv]
      change (U (retreat y (h.1 i),h.1 i))⁻¹*(U (z,h.1 j))⁻¹*
          U (retreat (retreat y (h.1 j)) (h.1 i),h.1 i)*U (retreat y (h.1 j),h.1 j)=_
      rw [←zyi,←zyj,retreat_advance]
      dsimp [a]
      group
    rw [he]
    simp only [actualOldNativeAffineSignedLower432,hi0,hj0,if_false,Bool.false_eq_true]
    change chord _=chord (plaquetteGroup U z (h.1 i) (h.1 j))
    simpa only [inv_inv] using chordConj (plaquetteGroup U z (h.1 i) (h.1 j)) a⁻¹
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffinePlaquetteSwapChord432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffineSignedPlaquetteChord432
