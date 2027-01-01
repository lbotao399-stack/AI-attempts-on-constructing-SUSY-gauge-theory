import ActualPortMarkedLocalBilinear432
import ActualPortMarkedStrength432
import ActualPortNativeTargetGaussian432

/-! Same finite physical marked word under the actual constant color
basis: both chiral bilinears with their -6 contacts and doubled-plaquette
strength-gluino insertions. One exterior map acts on the full ordered
product, before the undivided Berezin integral. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice Matrix
noncomputable section
set_option maxHeartbeats 1200000

inductive ActualPortFieldLight432
  | bilinear (upper:Bool)
  | strength (rho sigma alpha:Fin 4)
  deriving DecidableEq,Fintype

def actualPortBilinearSpin432 (upper:Bool):Op SpinIdx :=
  actualPortTargetChargeLight432 * ((1/2:ℂ) •
    (1 + (if upper then 1 else -1:ℂ) • grading))

def actualPortLocalTargetField432 {N:Side}[LinearOrder (Tx N (Fin 3))]
    (U:TargetNativeGaugeField (N*2))(x:Site N):
    ActualPortFieldLight432→actualPortGrass432 (Tx N (Fin 3))
  | .bilinear upper=>actualPortMarkedBilinearLight432 N x (actualPortBilinearSpin432 upper) 1
  | .strength rho sigma alpha=>∑ a:Fin 3,actualPortTargetStrengthLight432 U x rho sigma a •
      actualPortGrassGen432 (x,alpha,a)

def actualPortLocalNativeField432 {N:Side}[LinearOrder (Tx N (Fin 3))]
    (U:YM.Wilson.Config YM.CF.SU.group (YM.CF.Cube.More N))(x:Site N):
    ActualPortFieldLight432→actualPortGrass432 (Tx N (Fin 3))
  | .bilinear upper=>actualPortMarkedBilinearLight432 N x (actualPortBilinearSpin432 upper) YM.CF.SU.Pair.pairing
  | .strength rho sigma alpha=>∑ b:Fin 3,
      (∑ a:Fin 3,actualPortNativeStrengthPauli432 U x rho sigma a *
        actualPortAdjointLightMajoranaIntertwiner432 a b) • actualPortGrassGen432 (x,alpha,b)

theorem actualPortLocalFieldTransport432 {N:Side}[LinearOrder (Tx N (Fin 3))]
    (U:YM.Wilson.Config YM.CF.SU.group (YM.CF.Cube.More N))(x:Site N)(l:ActualPortFieldLight432):
    ExteriorAlgebra.map ((actualPortColorChange432 N actualPortMajoranaColorUnit432).valᵀ).toLin'
      (actualPortLocalTargetField432 (actualPortNativeGaugeField432 U) x l)=
        actualPortLocalNativeField432 U x l := by
  cases l with
  | bilinear upper =>
    exact actualPortMarkedBilinearTransport432 N x (actualPortBilinearSpin432 upper)
  | strength rho sigma alpha =>
    unfold actualPortLocalTargetField432 actualPortLocalNativeField432
    simp only [actualPortMarkedStrengthGeometry432]
    exact actualPortMarkedStrengthTransport432 N x alpha
      (fun a=>actualPortNativeStrengthPauli432 U x rho sigma a)

def actualPortTargetWord432 {N:Side}[LinearOrder (Tx N (Fin 3))]
    (U:TargetNativeGaugeField (N*2))(Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w:List (Site N×ActualPortFieldLight432)):actualPortGrass432 (Tx N (Fin 3)) :=
  (w.map fun e=>∑ l,Z e.2 l • actualPortLocalTargetField432 U e.1 l).prod

def actualPortNativeWord432 {N:Side}[LinearOrder (Tx N (Fin 3))]
    (U:YM.Wilson.Config YM.CF.SU.group (YM.CF.Cube.More N))
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w:List (Site N×ActualPortFieldLight432)):actualPortGrass432 (Tx N (Fin 3)) :=
  (w.map fun e=>∑ l,Z e.2 l • actualPortLocalNativeField432 U e.1 l).prod

theorem actualPortWholeWordTransport432 {N:Side}[LinearOrder (Tx N (Fin 3))]
    (U:YM.Wilson.Config YM.CF.SU.group (YM.CF.Cube.More N))
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w:List (Site N×ActualPortFieldLight432)):
    ExteriorAlgebra.map ((actualPortColorChange432 N actualPortMajoranaColorUnit432).valᵀ).toLin'
      (actualPortTargetWord432 (actualPortNativeGaugeField432 U) Z w)=
        actualPortNativeWord432 U Z w := by
  unfold actualPortTargetWord432 actualPortNativeWord432
  induction w with
  | nil=>simp
  | cons e w ih=>
    simp only [List.map_cons,List.prod_cons,map_mul,map_sum,map_smul,actualPortLocalFieldTransport432,ih]

end
end Paper
#print axioms Paper.actualPortLocalFieldTransport432
#print axioms Paper.actualPortWholeWordTransport432
