import XuGap.RegionPair
import XuGap.PhysicalEvenFamily

/-!
# Localized odd columns in the units of a separated word

The spectral pieces are the full column after a short time test.
Localization is defined by the two weak tests of RegionPair, for
all bounded-energy vectors and for rotations of the vacuum columns.
No bound on the norms of approximating local words is needed.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H L ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    {X : ContinuumSector S L ι} {e : GapScale} {m : ℕ} {C : ℝ}
    {Y : ℕ → H →L[ℂ] H} {f : ContDiffBump (0:ℝ)}

def ContinuumSector.columnAt (X : ContinuumSector S L ι)
    (w : LiftGrowth (S.cut e) Y m C) (f : ContDiffBump (0:ℝ)) (x : Spatial) :=
  S.transport (oddPlace e x) ((S.oddCuts X.ground e).column w (timeBump f))

def ContinuumSector.vacColumn (X : ContinuumSector S L ι)
    (w : LiftGrowth (S.cut e) Y m C) (f : ContDiffBump (0:ℝ)) :=
  (S.oddCuts X.ground e).column w (timeBump f) X.fields.vacuum

def columnRegion (e : GapScale) (x : Spatial) :=
  closedBall (oddPlace e x) (4*(e:ℝ)⁻¹)

structure LocalColumns (X : ContinuumSector S L ι)
    (w : LiftGrowth (S.cut e) Y m C) (f : ContDiffBump (0:ℝ)) : Prop where
  input : ∀ (x : Spatial) (v : H),
    RegionPair X.fields (columnRegion e x) true (S.lowInput e v)
      (X.columnAt w f x v) (X.columnAt (w.starred (S.cut_star _)) f x v)
  rotated : ∀ (g : L) (R : Spatial ≃ₗᵢ[ℝ] Spatial), X.action.momentum g = spatialTurn R →
    ∀ x : Spatial, RegionPair X.fields (columnRegion e x) true X.fields.vacuum
      ((S.spatialAt (e:ℝ)⁻¹).U x ((X.action.motion g).W (X.vacColumn w f)))
      ((S.spatialAt (e:ℝ)⁻¹).U x ((X.action.motion g).W
        (X.vacColumn (w.starred (S.cut_star _)) f)))

theorem columnRegion_apart {x y : Spatial} (h : 24 < ‖y-x‖) (e : GapScale) :
    apart (columnRegion e x) (columnRegion e y) := by
  simpa only [zero_add] using apart_translates (inv_pos.mpr e.property.1) 0 h

theorem ContinuumSector.odd_columnAt_bound (X : ContinuumSector S L ι)
    (w : LiftGrowth (S.cut e) Y m C) (f : ContDiffBump (0:ℝ)) (x : Spatial) :
    ‖X.columnAt w f x‖ ≤ 2 * liftCost C m (timeBump f) :=
  (S.transport_bound _ _).trans (((S.oddCuts X.ground e).transfer w).norm _ _)

variable {w : LiftGrowth (S.cut e) Y m C}

def LocalColumns.band (a : LocalColumns X w f) :
    OddBand H 24 (2 * liftCost C m (timeBump f)) (2 * liftCost C m (timeBump f)) where
  A := X.columnAt w f
  B := X.columnAt (w.starred (S.cut_star _)) f
  contA v := (S.transport_cont _ v).comp (oddPlace_cont e)
  contB v := (S.transport_cont _ v).comp (oddPlace_cont e)
  boundA := X.odd_columnAt_bound w f
  boundB := X.odd_columnAt_bound _ f
  locality x y h v := (a.input x v).exchange (columnRegion_apart h e) (a.input y v)

#print axioms XuGap.columnRegion_apart
#print axioms XuGap.ContinuumSector.odd_columnAt_bound

end XuGap
