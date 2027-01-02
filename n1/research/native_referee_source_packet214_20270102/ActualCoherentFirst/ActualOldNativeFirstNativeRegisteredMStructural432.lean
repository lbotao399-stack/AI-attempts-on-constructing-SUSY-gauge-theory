import ActualOldNativeFirstSignedRawMIDRead432
import ActualOldNativeRegisteredMStructuralCore432
/-! Literal FIRST compound raw registered mixed path bank.
Original raw lift 2(Lz−r)−eps, actual hard parity and MID
centered parent; actual noise path cut R/(2L). Parameter Fmf
is the original whole first compound Fourier symbol, with the
literal hard/MID residue and face rows retained. No numeric M
or support roster supplied independently. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex Step17Source.Occupied.Marked
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualSixPhysicalRows851
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
variable (N M:ℕ+)(L:ℕ)(hL:0<L)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
def hardMidParent (x:Paper.Lattice (N*2)):Paper.Lattice N:=
  fun μ=>(((x μ).val+2*N.val-1)/2:ℕ)
abbrev ActualFirstHardResidue432:=Fin 4→Fin 2
def registeredHardParity(x:Paper.Lattice (N*2)):ActualFirstHardResidue432:=
  fun i=>⟨((x i).val+2*N.val-1)%2,Nat.mod_lt _ (by decide)⟩
abbrev ActualFirstDoubledTwo432:=HistTwo⊕HistTwo
abbrev ActualFirstWholeMixedRow432(L:ℕ):=(MidResidue L×ActualFirstHardResidue432)×ActualFirstDoubledTwo432

variable (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)(R:ℕ)
local notation "DT" =>ActualFirstDoubledTwo432
local notation "FR" =>ActualFirstWholeMixedRow432 L
local notation "F" =>RegisteredFace (N*2).val
local notation "B" =>Link M.val
local notation "C" =>RegisteredFace M.val
local notation "IR" =>InputRow F B

def actualFirstNativeRegisteredMIDSite432(x:Site (N*2).val):Site N.val:=
  (siteEquiv N cutN).symm (hardMidParent N (siteEquiv (N*2) cutF x))

def actualFirstNativeRegisteredResidue432(x:Site (N*2).val):MidResidue L:=
  registeredResidue L hL (actualFirstNativeRegisteredMIDSite432 N cutF cutN x)

def actualFirstNativeRegisteredMixedRoute432(x:Site (N*2).val)(z:LiftVector):List Step:=
  let r:=actualCenteredMidResidue L (actualFirstNativeRegisteredResidue432 N L hL cutF cutN x)
  let e:=registeredHardParity N (siteEquiv (N*2) cutF x)
  canonicalRoute (fun i=>2*((L:ℤ)*z i-r i)-((e i).val:ℤ))

def actualFirstNativeRegisteredMixedPossible432(x:Site (N*2).val)(y:Site M.val):Prop:=
  ∃u:Fin 4→Fin (2*R+1),
    let z:=boundedLiftVector R u
    actualOldNativeMixedCellHit432 L (actualFirstNativeRegisteredMIDSite432 N cutF cutN x) z y∧
      (actualFirstNativeRegisteredMixedRoute432 N L hL cutF cutN x z).length≤R

def actualFirstNativeRegisteredMixedEntry432(Fmf:FlatSymbol FR DT)
    (Ubar:Config (N*2).val)(x:Site (N*2).val)(y:Site M.val)
    (a b:DT)(ca cb:Fin 3):ℝ:=by
  classical
  exact ∑u:Fin 4→Fin (2*R+1),
    let z:=boundedLiftVector R u
    let mid:=actualFirstNativeRegisteredMIDSite432 N cutF cutN x
    let re:=actualFirstNativeRegisteredResidue432 N L hL cutF cutN x
    let e:=registeredHardParity N (siteEquiv (N*2) cutF x)
    if actualOldNativeMixedCellHit432 L mid z y then
      actualPrescribedGaugePathCoefficient Fmf z Ubar R x
        (actualFirstNativeRegisteredMixedRoute432 N L hL cutF cutN x z) ((re,e),a) b ca cb
    else 0

theorem actualFirstNativeRegisteredMixedEntryZero432(Fmf:FlatSymbol FR DT)
    (Ubar:Config (N*2).val)(x:Site (N*2).val)(y:Site M.val)(a b:DT)(ca cb:Fin 3)
    (hout:¬actualFirstNativeRegisteredMixedPossible432 N M L hL cutF cutN R x y):
    actualFirstNativeRegisteredMixedEntry432 N M L hL cutF cutN R Fmf Ubar x y a b ca cb=0:=by
  classical
  unfold actualFirstNativeRegisteredMixedEntry432
  apply Finset.sum_eq_zero
  intro u _
  dsimp only
  split
  · rename_i hHit
    have hCut:¬(actualFirstNativeRegisteredMixedRoute432 N L hL cutF cutN x
        (boundedLiftVector R u)).length≤R:=fun hz=>hout ⟨u,hHit,hz⟩
    simp [actualPrescribedGaugePathCoefficient,hCut]
  · rfl

def actualFirstNativeRegisteredMStructural432(i:IR)(q:CC C):Prop:=
  match i with
  | .inl p=>actualFirstNativeRegisteredMixedPossible432 N M L hL cutF cutN R p.1.1 q.1.1
  | .inr e=>actualOldSameLevelPossible432 (R/(2*L)) e.1.1 q.1.1

def actualFirstNativeRegisteredM432(Fmf:FlatSymbol FR DT)(Fmn:FlatSymbol (Fin 4) DT)
    (Ubar:Config (N*2).val)(W:Config M.val):Matrix IR (CC C) ℝ:=
  fun i q=>match i with
    | .inl p=>actualFirstNativeRegisteredMixedEntry432 N M L hL cutF cutN R Fmf Ubar p.1.1 q.1.1
      (actualOldNativeDoubledFace432 p.1.2 p.2.1) (actualOldNativeDoubledFace432 q.1.2 q.2.1) p.2.2 q.2.2
    | .inr e=>actualCanonicalGaugeCoefficient Fmn W (R/(2*L)) e.1.1 q.1.1 e.1.2
      (actualOldNativeDoubledFace432 q.1.2 q.2.1) e.2 q.2.2

theorem actualFirstNativeRegisteredMStructuralZero432(Fmf:FlatSymbol FR DT)(Fmn:FlatSymbol (Fin 4) DT)
    (Ubar:Config (N*2).val)(W:Config M.val)(i:IR)(q:CC C)
    (hout:¬actualFirstNativeRegisteredMStructural432 N M L hL cutF cutN R i q):
    actualFirstNativeRegisteredM432 N M L hL cutF cutN R Fmf Fmn Ubar W i q=0:=by
  cases i with
  | inl p=>
    exact actualFirstNativeRegisteredMixedEntryZero432 N M L hL cutF cutN R Fmf Ubar p.1.1 q.1.1 _ _ _ _ hout
  | inr e=>
    exact actualOldSameLevelEntryStructuralZero432 Fmn W _ _ _ _ _ _ _ hout

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeRegisteredMixedEntryZero432
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeRegisteredMStructuralZero432
