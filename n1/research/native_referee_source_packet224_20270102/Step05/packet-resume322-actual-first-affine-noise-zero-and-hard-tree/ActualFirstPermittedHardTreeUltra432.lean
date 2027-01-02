import ActualFirstPermittedMIDTreeUltra432

/-! Fixed actual hard channel: one geometric coordinate-order
internal tree in each literal 16-site odd-root hard cell. The
order is fixed before sampling the independent MID tags. The
first-half edge of every axis is present; no hard-cell parity
equivariance under a signed channel is assumed. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
local instance : BEq Step := instBEqOfDecidableEq
variable (N:ℕ+)

abbrev ActualFixedHardTreeTag432:=Paper.Lattice N→FrameOrder

def actualHardLocalRoute432 (tag:ActualFixedHardTreeTag432 N)
    (m:Paper.Lattice N)(ε:ActualHardCellBits432):List Step:=
  actualOrderedLiftRoute (tag m) (fun j=>((ε j).val:ℤ))

theorem actualHardLocalRouteZero432 (tag:ActualFixedHardTreeTag432 N)(m:Paper.Lattice N):
    actualHardLocalRoute432 N tag m 0=[]:=by
  simp [actualHardLocalRoute432,actualOrderedLiftRoute,axisRoute]

theorem actualHardLocalRouteSingle432 (tag:ActualFixedHardTreeTag432 N)
    (m:Paper.Lattice N)(i:Fin 4):
    actualHardLocalRoute432 N tag m (actualHardCellSingleBit432 i)=[.inl i]:=by
  obtain ⟨j,hj⟩:=(tag m).surjective i
  fin_cases j <;>
    simp [actualHardLocalRoute432,actualOrderedLiftRoute,axisRoute,actualHardCellSingleBit432,
      ←hj,(tag m).injective.eq_iff]

theorem actualHardLocalRouteEnd432 (tag:ActualFixedHardTreeTag432 N)
    (m:Paper.Lattice N)(ε:ActualHardCellBits432):
    actualOccupiedPaperRouteEnd (Paper.fineSite m) (actualHardLocalRoute432 N tag m ε)=
      actualHardCellEncode432 N m ε:=by
  rw [actualPhysicalRouteEndCover432]
  funext j
  simp only [actualPhysicalCoverPoint432,actualHardLocalRoute432,actualOrderedLiftNet,
    actualHardCellEncode432,Pi.add_apply,Int.cast_natCast]

/-- Every prefix of the actual hard local route is the actual
route to the corresponding decoded hard vertex, in SAME cell. -/
theorem actualHardLocalRoutePrefix432 (tag:ActualFixedHardTreeTag432 N)
    (m:Paper.Lattice N)(ε:ActualHardCellBits432)(k:ℕ):
    let p:=(actualHardLocalRoute432 N tag m ε).take k
    let x:=actualOccupiedPaperRouteEnd (Paper.fineSite m) p
    hardMidParent N x=m ∧ actualHardLocalRoute432 N tag m (actualHardCellBits432 N x)=p:=by
  dsimp
  let p:=(actualHardLocalRoute432 N tag m ε).take k
  have hb(j:Fin 4):0≤signedNet p j ∧ signedNet p j<2:=by
    have h:=actualTreeOrderedPrefixBound432 (tag m) (fun j=>((ε j).val:ℤ)) j k
    have hε:=(ε j).isLt
    dsimp [p,actualHardLocalRoute432]
    omega
  let r:ActualHardCellBits432:=fun j=>⟨(signedNet p j).toNat,by have h:=hb j; omega⟩
  have hr(j:Fin 4):((r j).val:ℤ)=signedNet p j:=Int.toNat_of_nonneg (hb j).1
  have he:actualOccupiedPaperRouteEnd (Paper.fineSite m) p=
      actualHardCellEncode432 N m r:=by
    rw [actualPhysicalRouteEndCover432]
    funext j
    simp only [actualPhysicalCoverPoint432,actualHardCellEncode432,Pi.add_apply,←hr,Int.cast_natCast]
  rw [he,actualHardCellEncodeParent432,actualHardCellEncodeBits432]
  refine ⟨rfl,?_⟩
  simp only [actualHardLocalRoute432,hr]
  exact actualTreeOrderedPrefixRestore432 (tag m) (fun j=>((ε j).val:ℤ)) k

/-- A MID negative incoming edge enters this hard cell at its
one-axis first-half endpoint. Re-root the SAME fixed hard tree
there; all other MID incoming positive edges enter at odd root.
No arbitrary new local tree. -/
def actualHardEntryBits432 : Option (Fin 4)→ActualHardCellBits432
  | none=>0
  | some i=>actualHardCellSingleBit432 i

/-- True hard tree route from the entry point, where only a
root or a one-axis neighbor may be the entry. If the original
root path begins with that very first half, remove that prefix;
otherwise go back to the odd root then follow its original path.
This is geometric tree path construction, NOT removal of any
selected numerical path/read. -/
def actualHardEntryRoute432 (tag:ActualFixedHardTreeTag432 N)
    (m:Paper.Lattice N)(entry:Option (Fin 4))(ε:ActualHardCellBits432):List Step:=
  let p:=actualHardLocalRoute432 N tag m ε
  match entry with
  | none=>p
  | some i=>if p.head?=some (.inl i) then p.tail else .inr i::p

theorem actualHardEntryRouteEntry432 (tag:ActualFixedHardTreeTag432 N)
    (m:Paper.Lattice N)(entry:Option (Fin 4)):
    actualHardEntryRoute432 N tag m entry (actualHardEntryBits432 entry)=[]:=by
  cases entry <;>
    simp [actualHardEntryRoute432,actualHardEntryBits432,actualHardLocalRouteZero432,
      actualHardLocalRouteSingle432]

/-- Re-rooted internal tree path has exact endpoint, either using
the old route from odd root or its true first-half cancellation. -/
theorem actualHardEntryRouteEnd432 (tag:ActualFixedHardTreeTag432 N)
    (m:Paper.Lattice N)(entry:Option (Fin 4))(ε:ActualHardCellBits432):
    actualOccupiedPaperRouteEnd (actualHardCellEncode432 N m (actualHardEntryBits432 entry))
      (actualHardEntryRoute432 N tag m entry ε)=actualHardCellEncode432 N m ε:=by
  cases entry with
  | none=>
    rw [show actualHardEntryBits432 none=0 from rfl,actualHardCellEncodeZero432]
    exact actualHardLocalRouteEnd432 N tag m ε
  | some i=>
    rw [show actualHardEntryBits432 (some i)=actualHardCellSingleBit432 i from rfl,
      actualHardCellEncodeSingle432]
    change actualOccupiedPaperRouteEnd (Paper.fineSite m+Paper.unitStep i)
      (if (actualHardLocalRoute432 N tag m ε).head?=some (.inl i) then (actualHardLocalRoute432 N tag m ε).tail
        else .inr i::actualHardLocalRoute432 N tag m ε)=_
    split_ifs with h
    · have hp:actualHardLocalRoute432 N tag m ε=
          .inl i::(actualHardLocalRoute432 N tag m ε).tail:=by
        cases he:actualHardLocalRoute432 N tag m ε <;> simp_all
      have hr:=actualHardLocalRouteEnd432 N tag m ε
      rw [hp] at hr
      simpa only [actualOccupiedPaperRouteEnd,actualOccupiedPaperEnd] using hr
    · simp only [actualOccupiedPaperRouteEnd,actualOccupiedPaperEnd,add_sub_cancel_right]
      exact actualHardLocalRouteEnd432 N tag m ε

/-- Exact prefix property inside the same internal hard tree,
re-rooted only at the true incoming odd root or first-half
neighbor. Geometric route cancellation is not numerical path
support cancellation. -/
theorem actualHardEntryRoutePrefix432
    (tag:ActualFixedHardTreeTag432 N)(m:Paper.Lattice N)
    (entry:Option (Fin 4))(ε:ActualHardCellBits432)(k:ℕ):
    let p:=(actualHardEntryRoute432 N tag m entry ε).take k
    let x:=actualOccupiedPaperRouteEnd (actualHardCellEncode432 N m (actualHardEntryBits432 entry)) p
    hardMidParent N x=m ∧
      actualHardEntryRoute432 N tag m entry (actualHardCellBits432 N x)=p:=by
  cases entry with
  | none=>
    simp only [actualHardEntryRoute432,actualHardEntryBits432,actualHardCellEncodeZero432]
    exact actualHardLocalRoutePrefix432 N tag m ε k
  | some i=>
    let q:=actualHardLocalRoute432 N tag m ε
    have hentry:actualHardCellEncode432 N m (actualHardEntryBits432 (some i))=
        Paper.fineSite m+Paper.unitStep i:=actualHardCellEncodeSingle432 N m i
    by_cases h:q.head?=some (.inl i)
    · have hq:q=.inl i::q.tail:=by
        cases he:q <;> simp_all
      have hp:actualHardEntryRoute432 N tag m (some i) ε=q.tail:=by
        simp [actualHardEntryRoute432,q,h]
      have hprefix:=actualHardLocalRoutePrefix432 N tag m ε (k+1)
      rw [show actualHardLocalRoute432 N tag m ε=q from rfl,hq] at hprefix
      simp only [List.take_succ_cons,actualOccupiedPaperRouteEnd,actualOccupiedPaperEnd] at hprefix
      dsimp
      rw [hp,hentry]
      refine ⟨hprefix.1,?_⟩
      unfold actualHardEntryRoute432
      rw [hprefix.2]
      simp
    · have hp:actualHardEntryRoute432 N tag m (some i) ε=.inr i::q:=by
        simp [actualHardEntryRoute432,q,h]
      dsimp
      rw [hp]
      cases k with
      | zero=>
        simp only [List.take_zero,actualOccupiedPaperRouteEnd]
        rw [actualHardCellEncodeParent432,actualHardCellEncodeBits432,
          actualHardEntryRouteEntry432]
        exact ⟨rfl,rfl⟩
      | succ k=>
        rw [List.take_succ_cons,hentry]
        simp only [actualOccupiedPaperRouteEnd,actualOccupiedPaperEnd,add_sub_cancel_right]
        have hprefix:=actualHardLocalRoutePrefix432 N tag m ε k
        refine ⟨hprefix.1,?_⟩
        unfold actualHardEntryRoute432
        rw [hprefix.2]
        have hn:(q.take k).head?≠some (.inl i):=by
          cases k with
          | zero=>simp
          | succ k=>cases he:q with
            | nil=>simp [he]
            | cons s p=>simpa [he] using h
        simp [q,hn]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHardLocalRoutePrefix432
#print axioms Step17Source.Occupied.HardTwo.actualHardEntryRouteEnd432
