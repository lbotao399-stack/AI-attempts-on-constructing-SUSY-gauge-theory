import ActualFirstMixedStartupHybridRegion432
import ActualOldSameBareComparisonSignPart432

/-! Actual bare sign/projection finite path truncation by
literal capped block power j and bounded residual r<k.
Each finite grouped physical block is one Unit label;
all intermediate spin sites are enumerated even if its
coefficient vanishes. No uncapped microscopic splitting. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix YM.CF
open scoped Classical BigOperators
variable {N:ℕ+}{Read:Type}
local instance : NeZero N.val:=⟨N.ne_zero⟩

/-- Actual original countable power paths: one identity
path at power zero, then literal ordered intermediate site
and factor path labels. Fixed finite base kept roster. -/
def actualFirstBarePowerKeep432
    (A:ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
    (base:∀i j,Finset (A.Path i j)):
    (n:ℕ)→(i j:SpinSite N)→Finset ((ActualCountableColorPath.pow A n).Path i j)
  | 0,i,j=>{()}
  | n+1,i,j=>
    Finset.univ.biUnion (fun l:SpinSite N=>
      ((base i l).product (actualFirstBarePowerKeep432 A base n l j)).image
        (fun p=>⟨l,p.1,p.2⟩))

variable (cut:Paper.Lattice N)(V:Paper.GaugeField N)
variable (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ)
local notation "k" => actualBareSignBlockLength
local notation "H" => actualBarePhysicalBlockBank (actualBareCutH cut V) 1 readMap stride a
local notation "T" => actualBarePhysicalBlockBank (actualBareCutSlack cut V) 2 readMap stride a
local notation "D" => actualBarePhysicalBlockBank (actualBareCutCappedPower cut V k) (2*k) readMap stride a
/-- Complete sign-part paths at capped power <=B. Residual
power r<k all included, actual primitive H and D/T Unit path
blocks, all ordered intermediate spin sites. -/
def actualFirstBareSignKeep432 (B:ℕ)(i y:SpinSite N):
    Finset ((actualOldSameBareSignPartBank432 cut V readMap stride a).Path i y):=by
  classical
  exact Finset.univ.biUnion (fun l:SpinSite N=>
    (Finset.range (B+1)).biUnion (fun j=>
      (Finset.univ:Finset (Fin k)).biUnion (fun r=>
        Finset.univ.biUnion (fun m:SpinSite N=>
          ((actualFirstBarePowerKeep432 D (fun _ _=>{()}) j l m).product
            (actualFirstBarePowerKeep432 T (fun _ _=>{()}) r.val m y)).image
            (fun p=>
              let q:((if r.val<k then ActualCountableColorPath.mul
                  (ActualCountableColorPath.pow D j) (ActualCountableColorPath.pow T r.val)
                  else ActualCountableColorPath.zero).Path l y):=by
                simpa only [if_pos r.isLt] using (show
                  ((ActualCountableColorPath.mul (ActualCountableColorPath.pow D j)
                    (ActualCountableColorPath.pow T r.val)).Path l y) from ⟨m,p.1,p.2⟩)
              ⟨l,(),⟨j,⟨r.val,q⟩⟩⟩)))))

def actualFirstBareProjectionKeep432 (B:ℕ)(i y:SpinSite N):
    Finset ((actualBareInitialCutColorProjectionBank cut V readMap stride a).Path i y):=by
  classical
  exact {Sum.inl ()}∪(actualFirstBareSignKeep432 cut V readMap stride a B i y).image Sum.inr

/-- Same actual physical constant and projection keep on
same-level startup P* and its literal complement. -/
def actualFirstStartupReferenceKeep432(B:ℕ)(Vstar:XuGap.ActualFiniteSU2OverlapU01.Config N.val)
    (rate:ℝ)(readVs:(Paper.Lattice N×Fin 4)→List Read):
    ActualOldStartupKeep432 (actualOldStartupCountableWick432 Vstar cut readVs rate) where
  Pplus:=fun _ _=>{()}
  J:=fun _ _=>{()}
  Pminus:=fun _ _=>{()}
  P:=actualFirstBareProjectionKeep432 cut (actualNativeFieldToPaper N cut Vstar) readVs 1 rate B
  Pc:=fun i y=>{Sum.inl ()}∪
    (actualFirstBareProjectionKeep432 cut (actualNativeFieldToPaper N cut Vstar) readVs 1 rate B i y).image Sum.inr

end Step17Source.Occupied.Marked
