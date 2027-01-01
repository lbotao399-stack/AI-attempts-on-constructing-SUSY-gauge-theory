import ActualOccupiedCountableBandPhysicalBank432
import ActualBareWilsonGroupedSignRowTail432

/-! Actual initial bare Wilson projection in the SAME countable
color-block bank. The full k-step clipped block is one bounded
physical coefficient with its complete finite read hull, not a
sum of uncapped microscopic path absolute values. Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open Matrix YM.CF
open scoped Matrix BigOperators
variable {N:ℕ+}{Read:Type}

def actualMIDPhysicalHullRead (rad:ℕ)(x y:Paper.Lattice N):
    List (Paper.Lattice N×Fin 4):=
  (Finset.univ.filter (fun e:Paper.Lattice N×Fin 4=>
     Paper.distance x e.1≤rad+2 ∨ Paper.distance y e.1≤rad+2)).toList

/-- A complete bounded matrix block from literal finite propagation.
The unique short lift is valid on the original minimum-side condition
N>4*rad+4. For smaller N do not use this as a unique cover path.
Read hull includes all actual potentially contributing positive links. -/
def actualBarePhysicalBlockBank (A:Paper.FieldOp N)(rad:ℕ)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read where
  Path _ _:=Unit
  coeff x y _:=fun c d=>A (x.1,x.2,c) (y.1,y.2,d)
  lift x y _:=fun i=>(stride:ℤ)*((y.1 i-x.1 i).valMinAbs)
  reads x y _:= (actualMIDPhysicalHullRead rad x.1 y.1).flatMap readMap
  weight _ _ _:=Real.exp (a*(stride:ℝ)*(32*(2*rad+5:ℕ)^4:ℝ))
  weight_nonneg _ _ _:=(Real.exp_pos _).le

/-- Exact first physical target bare group: true H, T and its
full clipped power at k=32768. The scalar series coefficient is
the original actual SignScalar.c, no new graph fit. -/
def actualBareInitialColorProjectionBank (U:Paper.GaugeField (N*2))
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read:=
  let k:=actualBareSignBlockLength
  let H:=actualBarePhysicalBlockBank (actualBareH U) 1 readMap stride a
  let T:=actualBarePhysicalBlockBank (actualBareSlack U) 2 readMap stride a
  let D:=actualBarePhysicalBlockBank (actualBareCappedPower k U) (2*k) readMap stride a
  let powers:=fun j:ℕ=>ActualCountableColorPath.series
    (fun r=>(SignScalar.c (j*k+r):ℂ))
    (fun r=>if r<k then ActualCountableColorPath.mul
       (ActualCountableColorPath.pow D j) (ActualCountableColorPath.pow T r)
       else ActualCountableColorPath.zero)
  ActualCountableColorPath.scale (1/2:ℂ)
    (ActualCountableColorPath.add ActualCountableColorPath.one
      (ActualCountableColorPath.scale (1/16:ℂ)
        (ActualCountableColorPath.mul H (ActualCountableColorPath.series (fun _=>1) powers))))

/-- Same actual first bare bank evaluated on the compatible MID
array itself, after hard-two physical link map. Raw-U dependency
readMap must include both physical links AND all actual repair/
tree/clip selection reads of each MID argument. -/
def actualBareInitialMIDColorProjectionBank (Vf:Paper.GaugeField N)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read:=
  let k:=actualBareSignBlockLength
  let H:=actualBarePhysicalBlockBank (actualBareMIDH Vf) 1 readMap stride a
  let T:=actualBarePhysicalBlockBank (actualBareMIDSlack Vf) 2 readMap stride a
  let D:=actualBarePhysicalBlockBank (actualBareMIDCappedPower k Vf) (2*k) readMap stride a
  let powers:=fun j:ℕ=>ActualCountableColorPath.series
    (fun r=>(SignScalar.c (j*k+r):ℂ))
    (fun r=>if r<k then ActualCountableColorPath.mul
       (ActualCountableColorPath.pow D j) (ActualCountableColorPath.pow T r)
       else ActualCountableColorPath.zero)
  ActualCountableColorPath.scale (1/2:ℂ)
    (ActualCountableColorPath.add ActualCountableColorPath.one
      (ActualCountableColorPath.scale (1/16:ℂ)
        (ActualCountableColorPath.mul H (ActualCountableColorPath.series (fun _=>1) powers))))

/-- First physical hard stored-links of one MID read. No separate
coarse auxiliary gauge variable is generated here. -/
def actualFirstBareMIDRead (q:Paper.Lattice N×Fin 4):
    List (Paper.Lattice (N*2)×Fin 4):=
  [(Paper.fineSite q.1,q.2),(Paper.fineSite q.1+Paper.unitStep q.2,q.2)]

end Step17Source.Occupied.Marked
