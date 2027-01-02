import SelectedSector.Current
import XuGap.ActualTaggedCommonEquiv
import XuGap.IdentitySmear
import XuGap.PointFirst
import XuGap.PointEvaluation

/-! Literal faithful labels for the current, unit and lowest scalar
before rotating or invoking either of the two Wilson lines. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1800000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}
variable {W L : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
variable {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J : Current Q bar s}
    (Z : ContinuumSector S L (Bool × W)) (N : Laws J Z.fields)

abbrev Laws.Space := ActualFaithfulFieldSpace Z.fields N.tags.K N.anchors

abbrev Laws.fields := actualFaithfulPointMultiplet Z.fields N.tags.K N.anchors

abbrev Laws.chart := actualFaithfulChart Z N.tags.K N.anchors N.closure

def Laws.scalars : ActualFreeScalarAnchors Z N.anchors :=
  actualCommonFaithfulScalarAnchors Z N.tags.K N.tags.R N.tags.read N.tags.parity Q bar
    N.tags.hq N.tags.hb s J.J N.real J.cX J.c₀ J.nonzero J.chiral J.ward
    (J.M s) J.one J.B (N.star _ _) N.one J.curl

def Laws.phi : N.Space Z := actualFaithfulScalar Z N.tags.K N.anchors (N.scalars Z)

def Laws.unit : N.Space Z := actualFaithfulOne Z N.tags.K N.anchors (N.scalars Z)

theorem Laws.pointScalar : PointScalar (N.fields Z) (N.phi Z) :=
  ⟨actualFaithfulScalar_odd Z N.tags.K N.anchors (N.scalars Z),
   actualFaithfulScalar_real Z N.tags.K N.anchors (N.scalars Z)⟩

theorem Laws.identity : ScalarIdentity (N.fields Z) (N.unit Z) :=
  ⟨actualFaithfulOne_odd Z N.tags.K N.anchors (N.scalars Z),fun f =>
    ⟨_,actualFaithfulOne_real Z N.tags.K N.anchors (N.scalars Z) f⟩⟩

theorem Laws.mass : (N.chart Z).normalizedUnit (N.unit Z) :=
  actualFaithfulOne_compact Z N.tags.K N.anchors N.closure (N.scalars Z)

theorem Laws.original (u v : S.resolution.smooth) :
    (N.chart Z).point (N.phi Z) u v = (Z.fields.form (false,s)).read 0 u v :=
  actualFaithfulScalar_point_label Z N.tags.K N.anchors N.closure (N.scalars Z)
    (false,s) rfl u v

def Laws.equiv : N.Space Z ≃ₗ[ℂ] W :=
  actualTaggedCommonEquiv Z N.tags.K N.anchors N.tags.R N.tags.read N.tags.parity J.π
    N.faithful.total N.faithful.proj N.faithful.detect

theorem Laws.read (f : OriginalRealCompactTest) (p : Bool) (v : N.Space Z) :
    (N.fields Z).smear f p v = (Z.fields.smear (p,N.equiv Z v) f.val).act :=
  actualTaggedCommonEquiv_smear Z N.tags.K N.anchors N.tags.R N.tags.read N.tags.parity
    J.π N.faithful.total N.faithful.proj N.faithful.detect f p v

def Laws.atLabel (p : Bool) (w : W) : N.Space Z :=
  actualFaithfulLabel Z N.tags.K N.anchors (p,w)

theorem Laws.at_read (p : Bool) (w : W) : N.equiv Z (N.atLabel Z p w) = J.π p w :=
  actualTaggedCommonEquiv_single Z N.tags.K N.anchors N.tags.R N.tags.read N.tags.parity
    J.π N.faithful.total N.faithful.proj N.faithful.detect p w

theorem Laws.phi_read : N.equiv Z (N.phi Z) = s :=
  (N.at_read Z false s).trans J.evenS

theorem Laws.B_read : N.equiv Z (N.fields Z).Bstar = J.B :=
  (N.at_read Z false J.B).trans J.evenB

theorem Laws.J_read (i j : Fin 2) : N.equiv Z ((N.fields Z).J i j) = J.J i j :=
  (N.at_read Z false _).trans (J.evenJ i j)

theorem Laws.lift (v : N.Space Z) : v =
    N.atLabel Z false (N.equiv Z v) + N.atLabel Z true (N.equiv Z v) := by
  apply (N.equiv Z).injective
  rw [map_add,N.at_read,N.at_read,N.faithful.total]

theorem Laws.forms (v : N.Space Z) (x y : S.resolution.smooth) :
    (N.chart Z).point v x y = (Z.fields.form (false,N.equiv Z v)).read 0 x y +
      (Z.fields.form (true,N.equiv Z v)).read 0 x y := by
  conv_lhs => rw [N.lift Z v]
  rw [MultipletChart.point_add]
  exact congrArg₂ (· + ·)
    (actualFaithfulLabel_full_read Z N.tags.K N.anchors N.closure _ 0 x y)
    (actualFaithfulLabel_full_read Z N.tags.K N.anchors N.closure _ 0 x y)

theorem Laws.label_parity (p : Bool) (v : N.Space Z) :
    Z.fields.parity ((N.chart Z).label p v) = p := N.closure.parity p _

#print axioms XuGap.SelectedSector.Laws.Space
#print axioms XuGap.SelectedSector.Laws.fields
#print axioms XuGap.SelectedSector.Laws.chart
#print axioms XuGap.SelectedSector.Laws.scalars
#print axioms XuGap.SelectedSector.Laws.phi
#print axioms XuGap.SelectedSector.Laws.unit
#print axioms XuGap.SelectedSector.Laws.pointScalar
#print axioms XuGap.SelectedSector.Laws.identity
#print axioms XuGap.SelectedSector.Laws.mass
#print axioms XuGap.SelectedSector.Laws.original
#print axioms XuGap.SelectedSector.Laws.equiv
#print axioms XuGap.SelectedSector.Laws.read
#print axioms XuGap.SelectedSector.Laws.atLabel
#print axioms XuGap.SelectedSector.Laws.at_read
#print axioms XuGap.SelectedSector.Laws.phi_read
#print axioms XuGap.SelectedSector.Laws.B_read
#print axioms XuGap.SelectedSector.Laws.J_read
#print axioms XuGap.SelectedSector.Laws.lift
#print axioms XuGap.SelectedSector.Laws.forms
#print axioms XuGap.SelectedSector.Laws.label_parity
end XuGap.SelectedSector
