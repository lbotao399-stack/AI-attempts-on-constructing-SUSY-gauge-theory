import ActualCompoundProjectedWindowBinding432

/-! Actual Lemma 11.1 joint Gaussian factorization uses ONLY coordinates
read by the selected generated factors. Full active set, full A rows,
each existing principal window and mean remain unchanged. The support
preimage is a geometric witness, not a new integration roster. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.Sprint19 XuGap.MagneticGrid XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators

variable {I G R V : Type} [DecidableEq I] [DecidableEq G] [Fintype R]

/-- Restrict output index only, not active coordinates or the principal
compression. This is the principal marginal of full localized C. -/
def actualUsedCoordinateWindow (w:Windows I G)(S:Finset I):Windows S G where
  loc:=(⟨Subtype.val,Subtype.val_injective⟩ : S ↪ I).trans w.loc
  active:=w.active
  patch:=fun i=>w.patch i.1
  center:=fun i=>w.center i.1
  live:=fun i=>w.live i.1

theorem actualUsedCoordinateCovariance (w:Windows I G)(S:Finset I)(A:Rows G R)
    (i j:S):
    (actualUsedCoordinateWindow w S).cov A i j=w.cov A i.1 j.1:=by
  rfl

theorem actualUsedCoordinateMean (w:Windows I G)(S:Finset I)(A:Rows G R)
    (i:S):
    (actualUsedCoordinateWindow w S).mean A i=w.mean A i.1:=by
  rfl

/-- Every actual selected occurrence declares its actual used numerical
coordinates. The union has no coordinate for an unused optional label.
No overlap of duplicate read occurrences creates a new Gaussian variable. -/
def actualSelectedUsedCoordinates [Fintype V](zread:V→Finset I):Finset I:=
  Finset.univ.biUnion zread

theorem actualSelectedUsedCoordinateWitness [Fintype V](zread:V→Finset I)
    (i:actualSelectedUsedCoordinates zread):∃v,i.1∈zread v:=by
  classical
  unfold actualSelectedUsedCoordinates at i
  obtain ⟨v,_,hv⟩:=Finset.mem_biUnion.mp i.2
  exact ⟨v,hv⟩

def actualSelectedUsedCoordinateOwner [Fintype V](zread:V→Finset I)
    (i:actualSelectedUsedCoordinates zread):V:=
  Classical.choose (actualSelectedUsedCoordinateWitness zread i)

theorem actualSelectedUsedCoordinateOwner_mem [Fintype V](zread:V→Finset I)
    (i:actualSelectedUsedCoordinates zread):
    i.1∈zread (actualSelectedUsedCoordinateOwner zread i):=
  Classical.choose_spec (actualSelectedUsedCoordinateWitness zread i)

variable (N M:ℕ+) (L:ℕ)(cutN:Paper.Lattice N)
variable {C : Type}[Fintype V][Fintype G]
variable (D:V→ActualOutputDecoratedRead N M)(p:V→C)(site:G→FSite N)

/-- If the same numeric coordinate is read by two occurrences, its
literal full window includes its center, so both complete projected
supports intersect there and the owners are one actual component. -/
theorem actualUsedCoordinateSameComponent (w:Windows I G)(zread:V→Finset I)
    (hp:∀v u,p v=p u↔(actualProjectedDecoratedComponents N M L cutN D).Reachable v u)
    (hW:∀v i,i∈zread v→∀g,g∈w.patch i→site g∈(D v).fine.windowReads)
    (i:actualSelectedUsedCoordinates zread)(v:V)(hv:i.1∈zread v):
    p (actualSelectedUsedCoordinateOwner zread i)=p v:=by
  classical
  let g:=w.loc i.1
  have hg:g∈w.patch i.1:=w.center i.1
  have ha:site g∈(D (actualSelectedUsedCoordinateOwner zread i)).fine.windowReads:=
    hW _ _ (actualSelectedUsedCoordinateOwner_mem zread i) _ hg
  have hb:site g∈(D v).fine.windowReads:=hW _ _ hv _ hg
  apply (hp _ _).mpr
  apply actualProjectedSharedRead_join N M L cutN D _ _ (compoundNativeParent N M L cutN (site g))
  · exact actualProjectedFineReadMem N M L cutN _ (site g) (by simp [decoratedSupport,ha])
  · exact actualProjectedFineReadMem N M L cutN _ (site g) (by simp [decoratedSupport,hb])

/-- Correct restricted actual joined-window certificate, with no owner
assertion on unused active columns, and no replacement full Gram. -/
def actualSelectedUsedJoinedWindow (w:Windows I G)(zread:V→Finset I)
    (hp:∀v u,p v=p u↔(actualProjectedDecoratedComponents N M L cutN D).Reachable v u)
    (hW:∀v i,i∈zread v→∀g,g∈w.patch i→site g∈(D v).fine.windowReads):
    OriginalJoinedWindowSupport944 (actualUsedCoordinateWindow w (actualSelectedUsedCoordinates zread)) C:=
  actualProjectedSelectedJoinedWindow N M L cutN D p site
    (actualUsedCoordinateWindow w (actualSelectedUsedCoordinates zread))
    (actualSelectedUsedCoordinateOwner zread) hp
    (fun i g hg=>hW _ _ (actualSelectedUsedCoordinateOwner_mem zread i) _ hg)

theorem actualSelectedUsedCovarianceNoCross (w:Windows I G)(A:Rows G R)(zread:V→Finset I)
    (hp:∀v u,p v=p u↔(actualProjectedDecoratedComponents N M L cutN D).Reachable v u)
    (hW:∀v i,i∈zread v→∀g,g∈w.patch i→site g∈(D v).fine.windowReads)
    (i j:actualSelectedUsedCoordinates zread)
    (hne:p (actualSelectedUsedCoordinateOwner zread i)≠p (actualSelectedUsedCoordinateOwner zread j)):
    w.cov A i.1 j.1=0:=by
  rw [←actualUsedCoordinateCovariance w (actualSelectedUsedCoordinates zread) A]
  exact originalActualJoinedCovarianceZero944 _
    (actualSelectedUsedJoinedWindow N M L cutN D p site w zread hp hW) A i j hne

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualUsedCoordinateCovariance
#print axioms Step17Source.Occupied.HardTwo.actualUsedCoordinateMean
#print axioms Step17Source.Occupied.HardTwo.actualUsedCoordinateSameComponent
#print axioms Step17Source.Occupied.HardTwo.actualSelectedUsedCovarianceNoCross
