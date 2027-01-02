import ActualOldNativePhysicalWickPrimitiveAlgebra432
import OriginalActualNativeCenteredSiteCore851
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! The original grouped bare single-grid Wilson sign of the native
physical field, cut translated with the actual coordinate chart. Exact
copied original source expression: k=32768, rho=511/512, whole
site-spin-color HS block cap by the smooth profile, original sign
binomial recurrence. No hard-two/extra linked gauge field, and no
replacement of the capped power by an unbounded power off cap.
Physical source equality and row norm estimates separate. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators Matrix
open Matrix
noncomputable section
variable {n:ℕ}[NeZero n]{Read:Type}
def actualOldNativeBareCutShift432(cut:NativeSite n)(U:Config n)(μ:Fin 4):Op n:=
  fun i j=>if j.1=advance i.1 μ ∧ i.2.1=j.2.1 then
    (if toNativeSite i.1 μ=cut μ then -1 else 1)*(adjColor (U (i.1,μ)) i.2.2 j.2.2:ℂ) else 0

def actualOldNativeBareCutH432(cut:NativeSite n)(U:Config n):Op n:=
  chir*(-1+∑μ:Fin 4,((1-(1/2:ℂ) • (actualOldNativeBareCutShift432 cut U μ+
    star (actualOldNativeBareCutShift432 cut U μ)))+
    liftSpin (gammaSpin μ)*((1/2:ℂ) • (actualOldNativeBareCutShift432 cut U μ-
      star (actualOldNativeBareCutShift432 cut U μ)))))

def actualOldNativeBareCutSlack432(cut:NativeSite n)(U:Config n):Op n:=
  slack (actualOldNativeBareCutH432 cut U)

def actualOldNativeBareSiteBlockHSsq432(A:Op n)(x y:Site n):ℝ:=
  ∑a:Fin 4×Fin 3,∑b:Fin 4×Fin 3,‖A (x,a.1,a.2) (y,b.1,b.2)‖^2

def actualOldNativeBareBlockProfile432(z:ℝ):ℝ:=Real.smoothTransition ((4-z)/3)
def actualOldNativeBareBlockRho432:ℝ:=511/512
def actualOldNativeBareBlockLength432:ℕ:=32768
def actualOldNativeBareBlockScale432(k:ℕ):ℝ:=12*actualOldNativeBareBlockRho432^(2*k)

def actualOldNativeBareCappedBlocks432(k:ℕ)(A:Op n):Op n:=
  fun p q=>(actualOldNativeBareBlockProfile432
    (actualOldNativeBareSiteBlockHSsq432 A p.1 q.1/actualOldNativeBareBlockScale432 k):ℂ)*A p q

def actualOldNativeBareCutCappedPower432(cut:NativeSite n)(U:Config n)(k:ℕ):Op n:=
  actualOldNativeBareCappedBlocks432 k ((actualOldNativeBareCutSlack432 cut U)^k)

theorem actualOldNativeBareCutCappedPowerEq432(cut:NativeSite n)(U:Config n)(k:ℕ)
    (h:∀x y,actualOldNativeBareSiteBlockHSsq432 ((actualOldNativeBareCutSlack432 cut U)^k) x y≤
      actualOldNativeBareBlockScale432 k):
    actualOldNativeBareCutCappedPower432 cut U k=(actualOldNativeBareCutSlack432 cut U)^k:=by
  have hScale:0<actualOldNativeBareBlockScale432 k:=by
    unfold actualOldNativeBareBlockScale432 actualOldNativeBareBlockRho432
    positivity
  ext i j
  unfold actualOldNativeBareCutCappedPower432 actualOldNativeBareCappedBlocks432 actualOldNativeBareBlockProfile432
  have hh : actualOldNativeBareSiteBlockHSsq432 ((actualOldNativeBareCutSlack432 cut U)^k) i.1 j.1 / actualOldNativeBareBlockScale432 k ≤ 1 :=
    (div_le_iff₀ hScale).mpr (by simpa only [one_mul] using h i.1 j.1)
  rw [Real.smoothTransition.one_of_one_le (by linarith),Complex.ofReal_one,one_mul]

def actualOldNativeBareDistance432(x y:Site n):ℕ:=
  Finset.univ.sup fun i:Fin 4=>((toNativeSite x i-toNativeSite y i).valMinAbs).natAbs

def actualOldNativeBareHullRead432(rad:ℕ)(x y:Site n):List (Link n):=
  (Finset.univ.filter fun e:Link n=>
    actualOldNativeBareDistance432 x e.1≤rad+2 ∨ actualOldNativeBareDistance432 y e.1≤rad+2).toList

def actualOldNativeBarePhysicalBlockBank432(A:Op n)(rad:ℕ)(readMap:Link n→List Read)
    (stride:ℕ)(a:ℝ):ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read where
  Path _ _:=Unit
  coeff x y _:=fun c d=>A (x.1,x.2,c) (y.1,y.2,d)
  lift x y _:=fun i=>(stride:ℤ)*((toNativeSite y.1 i-toNativeSite x.1 i).valMinAbs)
  reads x y _:= (actualOldNativeBareHullRead432 rad x.1 y.1).flatMap readMap
  weight _ _ _:=Real.exp (a*(stride:ℝ)*(32*(2*rad+5:ℕ)^4:ℝ))
  weight_nonneg _ _ _:=(Real.exp_pos _).le

def actualOldNativeBareInitialCutColorProjectionBank432(cut:NativeSite n)(V:Config n)
    (readMap:Link n→List Read)(stride:ℕ)(a:ℝ):
    ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read:=
  let k:=actualOldNativeBareBlockLength432
  let H:=actualOldNativeBarePhysicalBlockBank432 (actualOldNativeBareCutH432 cut V) 1 readMap stride a
  let T:=actualOldNativeBarePhysicalBlockBank432 (actualOldNativeBareCutSlack432 cut V) 2 readMap stride a
  let D:=actualOldNativeBarePhysicalBlockBank432 (actualOldNativeBareCutCappedPower432 cut V k) (2*k) readMap stride a
  let powers:=fun j:ℕ=>ActualCountableColorPath.series
    (fun r=>(signCoeff (j*k+r):ℂ))
    (fun r=>if r<k then ActualCountableColorPath.mul
      (ActualCountableColorPath.pow D j) (ActualCountableColorPath.pow T r) else ActualCountableColorPath.zero)
  ActualCountableColorPath.scale (1/2:ℂ)
    (ActualCountableColorPath.add ActualCountableColorPath.one
      (ActualCountableColorPath.scale (1/16:ℂ)
        (ActualCountableColorPath.mul H (ActualCountableColorPath.series (fun _=>1) powers))))

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareCutCappedPowerEq432
#print axioms Step17Source.Occupied.Marked.actualOldNativeBarePhysicalBlockBank432
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareInitialCutColorProjectionBank432
