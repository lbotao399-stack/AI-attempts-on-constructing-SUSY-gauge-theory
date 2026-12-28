import XuGap.AnnularLine
import XuGap.SiteDescent

/-!
# Compact annular bounds for the two physical displacement words
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}

variable {u z : WeylPair} {s a d b : V} {p q : Bool} {T t : ℝ}

theorem MultipletChart.annular_N (hs : SingleParity F p s) (hd : SingleParity F q d)
    (hx : x ≠ 0) : AnnularCuts J (C.logN x s d) :=
  ((C.annular_pair hd hs hx).minus (C.annular_pair hs hd hx)).radius

theorem MultipletChart.annular_M (v : MovingSite F x u z s a d b) (hx : x ≠ 0) :
    AnnularCuts J (C.logM x s a d b) :=
  (((C.annular_pair v.primitive v.scalar hx).minus
    (C.annular_pair v.scalar v.primitive hx)).plus
    ((C.annular_pair v.velocity v.current hx).plus
      (C.annular_pair v.current v.velocity hx))).radius

variable {C}

theorem MovingSite.short_M (v : MovingSite F x u z s a d b) (hx : x ≠ 0)
    (A : ShortExpansion J (C.logM x s a d b)) :
    ∃ k U, WilsonAlong J k U (C.logM x s a d b) :=
  A.along (C.annular_M v hx)

theorem MultipletChart.short_N (hs : SingleParity F false s) (hx : x ≠ 0)
    (A : ShortExpansion J (C.logN x s (F.oneForm (spaceVector x) z))) :
    ∃ k U, WilsonAlong J k U (C.logN x s (F.oneForm (spaceVector x) z)) :=
  A.along (C.annular_N hs (F.oneForm_odd _ _) hx)

#print axioms XuGap.MultipletChart.annular_N
#print axioms XuGap.MultipletChart.annular_M
#print axioms XuGap.MovingSite.short_M
#print axioms XuGap.MultipletChart.short_N

end XuGap
