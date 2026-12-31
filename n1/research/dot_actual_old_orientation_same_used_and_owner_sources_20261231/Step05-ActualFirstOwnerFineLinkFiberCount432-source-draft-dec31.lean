import Step05ActualFirstRawCompoundResidue432

/-! Original physical raw hard-fine parent fiber for ancillary
frozen links and local window-log link blocks. One raw stored
link, not color duplicated and not MID-only fiber. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators
variable (N M:ℕ+)(L:ℕ)(cutN:Paper.Lattice N)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

def actualFirstOwnerRawResidueFin432 (hL:0<L)(x:Paper.Lattice (N*2))(a:Fin 4):Fin (2*L):=
  ⟨(actualFirstRawCompoundResidue432 N L cutN x a).toNat,by
    have h:=actualFirstRawCompoundResidueBound432 N L cutN hL x a
    omega⟩

theorem actualFirstOwnerRawResidueFinValue432 (hL:0<L)(x:Paper.Lattice (N*2))(a:Fin 4):
    ((actualFirstOwnerRawResidueFin432 N L cutN hL x a).val:ℤ)=
      actualFirstRawCompoundResidue432 N L cutN x a:=by
  exact Int.toNat_of_nonneg (actualFirstRawCompoundResidueBound432 N L cutN hL x a).1

def actualFirstOwnerRawLinkFiberEmbedding432 (hL:0<L)(hNM:N.val=L*M.val):
    (Paper.Lattice (N*2)×Fin 4)↪
      NativeSite M.val×(Fin 4→Fin (2*L))×Fin 4 where
  toFun e:=(compoundNativeParent N M L cutN e.1,
    actualFirstOwnerRawResidueFin432 N L cutN hL e.1,e.2)
  inj' :=by
    intro x y he
    have hp:=congrArg Prod.fst he
    have hr:=congrArg (fun u=>u.2.1) he
    have hd:=congrArg (fun u=>u.2.2) he
    apply Prod.ext
    · funext a
      have hx:=actualFirstRawCompoundResidueCoord432 N M L cutN hL hNM x.1 a
      have hy:=actualFirstRawCompoundResidueCoord432 N M L cutN hL hNM y.1 a
      have hR:=congrArg (fun v=>(v a).val) hr
      have hRi:=congrArg (fun t:ℕ=>(t:ℤ)) hR
      rw [actualFirstOwnerRawResidueFinValue432,actualFirstOwnerRawResidueFinValue432] at hRi
      rw [hx,hy,show compoundNativeParent N M L cutN x.1=
        compoundNativeParent N M L cutN y.1 from hp,hRi]
    · exact hd

theorem actualFirstOwnerRawLinkFiberCount432 (hL:0<L)(hNM:N.val=L*M.val)
    (S:Finset (NativeSite M.val))(E:Finset (Paper.Lattice (N*2)×Fin 4))
    (hE:∀e∈E,compoundNativeParent N M L cutN e.1∈S):
    E.card≤S.card*((2*L)^4*4):=by
  classical
  let emb:=actualFirstOwnerRawLinkFiberEmbedding432 N M L cutN hL hNM
  have hsub:E.map emb⊆S.product (Finset.univ:Finset ((Fin 4→Fin (2*L))×Fin 4)):=by
    intro z hz
    obtain ⟨e,he,rfl⟩:=Finset.mem_map.mp hz
    exact Finset.mem_product.mpr ⟨hE e he,Finset.mem_univ _⟩
  calc
    _=(E.map emb).card:=(Finset.card_map emb).symm
    _≤_:=Finset.card_le_card hsub
    _=_:=by simp [Fintype.card_prod,Fintype.card_pi]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstOwnerRawLinkFiberCount432
