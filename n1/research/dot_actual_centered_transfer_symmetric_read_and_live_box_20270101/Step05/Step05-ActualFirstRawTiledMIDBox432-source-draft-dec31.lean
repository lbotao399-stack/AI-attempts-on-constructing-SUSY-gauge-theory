import Step05ActualFirstCompoundCopyMID432
import ActualOldRegisteredFineBoxRoster432
import ActualCompoundOwnerAncestorCounts432

/-! Literal original first Box raw tile labels. The designated
MID positive face contributes its four physical fine tiles at
the actual odd hard root (cut reentry before modular evaluation).
The containing MID Box is fixed before selection. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators
variable (N M:ℕ+)(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local notation "MF" => RegisteredFace N.val
local notation "RF" => RegisteredFace (N*2).val
local notation "C" => RegisteredFace M.val

def actualFirstRawMIDTileOffset432(p:MF)(ab:Fin 2×Fin 2):Offset:=
  fun i=>if i=orderedFaceAxis p.2 0 then ab.1 else
    if i=orderedFaceAxis p.2 1 then ab.2 else 0

def actualFirstRawMIDTile432 (p:MF)(ab:Fin 2×Fin 2):RF:=
  ((siteEquiv (N*2) cutF).symm
    (hardCellSite N (siteEquiv N cutN p.1) (actualFirstRawMIDTileOffset432 N p ab)),p.2)

theorem actualFirstOrderedFaceAxesDistinct432(p:HistTwo):
    orderedFaceAxis p 0≠orderedFaceAxis p 1:=by
  exact (by decide:∀p:HistTwo,orderedFaceAxis p 0≠orderedFaceAxis p 1) p

theorem actualFirstRawMIDTileParent432(p:MF)(ab:Fin 2×Fin 2):
    hardMidParent N (siteEquiv (N*2) cutF (actualFirstRawMIDTile432 N cutF cutN p ab).1)=
      siteEquiv N cutN p.1:=by
  simp [actualFirstRawMIDTile432,hardCellSite_parent]

/-- A tile retains the same true physical plane and its unique
hard MID parent. Thus two distinct MID faces cannot contribute
the same raw tile to any two coarse Boxes. -/
theorem actualFirstRawMIDTileSameBase432(p q:MF)(ab cd:Fin 2×Fin 2)
    (h:actualFirstRawMIDTile432 N cutF cutN p ab=actualFirstRawMIDTile432 N cutF cutN q cd):p=q:=by
  apply Prod.ext
  · apply (siteEquiv N cutN).injective
    rw [←actualFirstRawMIDTileParent432 N cutF cutN p ab,←actualFirstRawMIDTileParent432 N cutF cutN q cd,h]
  · exact congrArg Prod.snd h

theorem actualFirstRawMIDTileInjective432:
    Function.Injective (fun z:MF×(Fin 2×Fin 2)=>actualFirstRawMIDTile432 N cutF cutN z.1 z.2):=by
  intro z w h
  have hp:=actualFirstRawMIDTileSameBase432 N cutF cutN z.1 w.1 z.2 w.2 h
  have hz:=congrArg (fun f:RF=>hardCellOffset N (siteEquiv (N*2) cutF f.1)) h
  have ho:actualFirstRawMIDTileOffset432 N z.1 z.2=actualFirstRawMIDTileOffset432 N w.1 w.2:=by
    simpa [actualFirstRawMIDTile432,show ∀(x:Paper.Lattice N)(a:Offset),
        hardCellOffset N (hardCellSite N x a)=a from
        fun x a=>congrArg Prod.snd ((hardCellEquiv N).right_inv (x,a))] using hz
  apply Prod.ext hp
  apply Prod.ext
  · have he:=congrFun ho (orderedFaceAxis z.1.2 0)
    simpa [actualFirstRawMIDTileOffset432,hp] using he
  · have he:=congrFun ho (orderedFaceAxis z.1.2 1)
    simpa [actualFirstRawMIDTileOffset432,hp,Ne.symm (actualFirstOrderedFaceAxesDistinct432 z.1.2),
      Ne.symm (actualFirstOrderedFaceAxesDistinct432 w.1.2)] using he

def actualFirstRegisteredRawTiledBox432(L K:ℕ)(q:C):Finset RF:=
  ((actualOldRegisteredFineBox432 (N:=N) L K q).product
    (Finset.univ:Finset(Fin 2×Fin 2))).image
    (fun z=>actualFirstRawMIDTile432 N cutF cutN z.1 z.2)

theorem actualFirstRegisteredRawTiledBoxCard432(L K:ℕ)(hL:0<L)(hNM:N.val=L*M.val)(q:C):
    (actualFirstRegisteredRawTiledBox432 N M cutF cutN L K q).card≤
      24*L^4*(2*K+1)^4:=by
  classical
  unfold actualFirstRegisteredRawTiledBox432
  apply Finset.card_image_le.trans
  rw [Finset.card_product,show (Finset.univ:Finset(Fin 2×Fin 2)).card=4 by decide]
  have h:=Nat.mul_le_mul_right 4 (actualOldRegisteredFineBoxCard432 (N:=N)(M:=M) L K hL hNM q)
  simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h

/-- Raw tile membership can be pulled to its UNIQUE MID source.
The projected coarse column radius uses the true MID parent and
no hard raw-face multiplicity. -/
theorem actualFirstRegisteredRawTiledBoxSameSource432(L K:ℕ)(q q':C)(f:RF)
    (h1:f∈actualFirstRegisteredRawTiledBox432 N M cutF cutN L K q)
    (h2:f∈actualFirstRegisteredRawTiledBox432 N M cutF cutN L K q'):
    ∃p:MF,p∈actualOldRegisteredFineBox432 L K q∧p∈actualOldRegisteredFineBox432 L K q':=by
  obtain ⟨z,hz,he⟩:=Finset.mem_image.mp h1
  obtain ⟨w,hw,he'⟩:=Finset.mem_image.mp h2
  have hp:=actualFirstRawMIDTileSameBase432 N cutF cutN z.1 w.1 z.2 w.2 (he.trans he'.symm)
  exact ⟨z.1,(Finset.mem_product.mp hz).1,by simpa [hp] using (Finset.mem_product.mp hw).1⟩

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstRegisteredRawTiledBoxCard432
