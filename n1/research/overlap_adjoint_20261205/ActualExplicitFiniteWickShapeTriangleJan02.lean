import ActualExplicitMasterNumericReentryJan02

/-! The original finite O/C shape composition. Each of the nine
primitive retained master labels is unchanged across all fills;
the dependent product, sum and continued side grammar transports
the same label, not a same-cardinality replacement. -/
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948
open OriginalActualThreeListPhysicalPaths851
open OriginalActualThreeListOpenPairPaths851 OriginalOffcapInheritedThreeListPair948
open ActualFinitePathReadAgreement432
noncomputable section
variable {I J K Read:Type}
def ActualFiniteShapeTriangleJan02
    {A B C:PathMatrix I J}{a:ActualPathReadRegistry432 A Read}
    {b:ActualPathReadRegistry432 B Read}{c:ActualPathReadRegistry432 C Read}
    {P Q R:Read→Prop}(u:ActualFinitePathReadAgreement432 a b P)
    (v:ActualFinitePathReadAgreement432 b c Q)
    (w:ActualFinitePathReadAgreement432 a c R):Prop :=
  ∀i j p,v.shape i j (u.shape i j p)=w.shape i j p

namespace ActualFiniteShapeTriangleJan02
variable {P Q R:Read→Prop}
variable {A B C:PathMatrix I J}{a:ActualPathReadRegistry432 A Read}
variable {b:ActualPathReadRegistry432 B Read}{c:ActualPathReadRegistry432 C Read}
variable {u:ActualFinitePathReadAgreement432 a b P}{v:ActualFinitePathReadAgreement432 b c Q}
variable {w:ActualFinitePathReadAgreement432 a c R}

theorem refl(a:ActualPathReadRegistry432 A Read):
    ActualFiniteShapeTriangleJan02
      (ActualFinitePathReadAgreement432.refl (agree:=P) a)
      (ActualFinitePathReadAgreement432.refl (agree:=Q) a)
      (ActualFinitePathReadAgreement432.refl (agree:=R) a):=by
  intro i j p;rfl

theorem mul [Fintype J] {D E F:PathMatrix J K}
    {d:ActualPathReadRegistry432 D Read}{e:ActualPathReadRegistry432 E Read}
    {f:ActualPathReadRegistry432 F Read}
    {u':ActualFinitePathReadAgreement432 d e P}{v':ActualFinitePathReadAgreement432 e f Q}
    {w':ActualFinitePathReadAgreement432 d f R}
    (h:ActualFiniteShapeTriangleJan02 u v w)(h':ActualFiniteShapeTriangleJan02 u' v' w'):
    ActualFiniteShapeTriangleJan02 (u.mul u') (v.mul v') (w.mul w'):=by
  intro i k p
  rcases p with ⟨j,p,q⟩
  exact congrArg (fun x=>⟨j,x⟩) (Prod.ext (h i j p) (h' j k q))

theorem transpose(h:ActualFiniteShapeTriangleJan02 u v w):
    ActualFiniteShapeTriangleJan02 u.transpose v.transpose w.transpose:=fun j i p=>h i j p

theorem adj(h:ActualFiniteShapeTriangleJan02 u v w):
    ActualFiniteShapeTriangleJan02 u.adj v.adj w.adj:=fun j i p=>h i j p

theorem add {D E F:PathMatrix I J}
    {d:ActualPathReadRegistry432 D Read}{e:ActualPathReadRegistry432 E Read}
    {f:ActualPathReadRegistry432 F Read}
    {u':ActualFinitePathReadAgreement432 d e P}{v':ActualFinitePathReadAgreement432 e f Q}
    {w':ActualFinitePathReadAgreement432 d f R}
    (h:ActualFiniteShapeTriangleJan02 u v w)(h':ActualFiniteShapeTriangleJan02 u' v' w'):
    ActualFiniteShapeTriangleJan02 (u.add u') (v.add v') (w.add w'):=by
  intro i j p
  cases p with
  | inl p=>exact congrArg Sum.inl (h i j p)
  | inr p=>exact congrArg Sum.inr (h' i j p)

theorem scale(h:ActualFiniteShapeTriangleJan02 u v w)(z:ℂ):
    ActualFiniteShapeTriangleJan02 (u.scale z) (v.scale z) (w.scale z):=h

theorem col {D E F:PathMatrix I K}
    {d:ActualPathReadRegistry432 D Read}{e:ActualPathReadRegistry432 E Read}
    {f:ActualPathReadRegistry432 F Read}
    {u':ActualFinitePathReadAgreement432 d e P}{v':ActualFinitePathReadAgreement432 e f Q}
    {w':ActualFinitePathReadAgreement432 d f R}
    (h:ActualFiniteShapeTriangleJan02 u v w)(h':ActualFiniteShapeTriangleJan02 u' v' w'):
    ActualFiniteShapeTriangleJan02 (u.col u') (v.col v') (w.col w'):=by
  intro i j p
  cases j with
  | inl j=>exact h i j p
  | inr k=>exact h' i k p

theorem row {D E F:PathMatrix K J}
    {d:ActualPathReadRegistry432 D Read}{e:ActualPathReadRegistry432 E Read}
    {f:ActualPathReadRegistry432 F Read}
    {u':ActualFinitePathReadAgreement432 d e P}{v':ActualFinitePathReadAgreement432 e f Q}
    {w':ActualFinitePathReadAgreement432 d f R}
    (h:ActualFiniteShapeTriangleJan02 u v w)(h':ActualFiniteShapeTriangleJan02 u' v' w'):
    ActualFiniteShapeTriangleJan02 (u.row u') (v.row v') (w.row w') :=
  transpose (col (transpose h) (transpose h'))

theorem anti {A B C:PathMatrix I I}
    {a:ActualPathReadRegistry432 A Read}{b:ActualPathReadRegistry432 B Read}
    {c:ActualPathReadRegistry432 C Read}
    {u:ActualFinitePathReadAgreement432 a b P}{v:ActualFinitePathReadAgreement432 b c Q}
    {w:ActualFinitePathReadAgreement432 a c R}
    (h:ActualFiniteShapeTriangleJan02 u v w):
    ActualFiniteShapeTriangleJan02 u.anti v.anti w.anti:=
  add (scale h (1/2)) (scale (transpose h) (-1/2))

theorem continued {A B C:PathMatrix I I}
    {a:ActualPathReadRegistry432 A Read}{b:ActualPathReadRegistry432 B Read}
    {c:ActualPathReadRegistry432 C Read}
    {u:ActualFinitePathReadAgreement432 a b P}{v:ActualFinitePathReadAgreement432 b c Q}
    {w:ActualFinitePathReadAgreement432 a c R}
    (h:ActualFiniteShapeTriangleJan02 u v w)(side:I→ActualList):
    ActualFiniteShapeTriangleJan02 (u.continued side) (v.continued side) (w.continued side):=by
  classical
  intro i j p
  by_cases hs:side i=side j
  · simpa [ActualFinitePathReadAgreement432.continued,continuedPath,chooseSource,hs]
      using anti h i j p
  · simpa [ActualFinitePathReadAgreement432.continued,continuedPath,chooseSource,hs]
      using h i j p

end ActualFiniteShapeTriangleJan02

open ActualFiniteShapeTriangleJan02
variable {N M:ℕ+}
variable {B C D:ActualOldResolvedWick432 N M Read}{P Q R:Read→Prop}
variable (u:ActualOldResolvedWickReadAgreement432 B C P)
variable (v:ActualOldResolvedWickReadAgreement432 C D Q)
variable (w:ActualOldResolvedWickReadAgreement432 B D R)
variable (hp:ActualFiniteShapeTriangleJan02 u.plus v.plus w.plus)
variable (hj:ActualFiniteShapeTriangleJan02 u.J v.J w.J)
variable (hc:ActualFiniteShapeTriangleJan02 u.Pc v.Pc w.Pc)
variable (hm:ActualFiniteShapeTriangleJan02 u.minus v.minus w.minus)
variable (hP:ActualFiniteShapeTriangleJan02 u.P v.P w.P)
variable (hM:ActualFiniteShapeTriangleJan02 u.M0 v.M0 w.M0)
variable (hMc:ActualFiniteShapeTriangleJan02 u.Mc v.Mc w.Mc)
variable (he:ActualFiniteShapeTriangleJan02 u.Ep v.Ep w.Ep)
variable (hh:ActualFiniteShapeTriangleJan02 u.Eh v.Eh w.Eh)

theorem actualFiniteCreationTriangleJan02:
    ActualFiniteShapeTriangleJan02 (creation u.plus u.J u.Pc)
      (creation v.plus v.J v.Pc) (creation w.plus w.J w.Pc) :=
  col (transpose (mul hp hj))
    (col (col hc (refl _)) (col (refl _) (refl _)))

theorem actualFiniteRemovalTriangleJan02:
    ActualFiniteShapeTriangleJan02 (removal u.minus u.P)
      (removal v.minus v.P) (removal w.minus w.P) :=
  row hm (row (row (refl _) (adj hP)) (row (refl _) (refl _)))

theorem actualFinitePhysicalOpenTriangleJan02:
    ActualFiniteShapeTriangleJan02 u.physicalOpen v.physicalOpen w.physicalOpen :=
  col (transpose (mul he (actualFiniteCreationTriangleJan02 u v w hp hj hc)))
    (mul (actualFiniteRemovalTriangleJan02 u v w hm hP) hh)

theorem actualFinitePhysicalPairTriangleJan02:
    ActualFiniteShapeTriangleJan02 u.physicalPair v.physicalPair w.physicalPair :=
  let Y:=actualFiniteRemovalTriangleJan02 u v w hm hP
  let X:=actualFiniteCreationTriangleJan02 u v w hp hj hc
  continued (add (transpose (mul (mul Y hM) X)) (mul (mul Y hMc) X)) actualSide

end
end Step17Source.Occupied.Marked
