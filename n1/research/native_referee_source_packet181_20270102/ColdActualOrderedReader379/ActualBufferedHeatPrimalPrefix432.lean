import YM.Extra.WILSON_STARTUP.Design
import YM.CF.Reef.Pole
import YM.RG.Masks
/-! Literal Vale.Bob ren/basicP and Nova.Era Calm / Nova.Rune primal
declaration prefix, with actual installed Design.bulk and actual
residual and Reef.echo. This is not a simple Wilson action alias. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Vale
open Function Filter Lattice Laurent Wilson RG Pressure Reef WilsonStartup Finset
open scoped BigOperators Classical
open YM.CF.SU
local notation "G5"=>SU.group
variable {n:Side}
abbrev ren(B:Clip)(U:Config G5 n):= energy U - ∑ i:Pressure.Cell n, Design.bulk B*residual G5 i U
def basicP(B:Clip)(U:Config G5 n):= (ren B U + ren B (echo U))/2
end YM.CF.Vale
namespace YM.CF.Nova
open Lattice Laurent Cube SU Vale RG Wilson WilsonStartup
def Calm(G:Gauge)(n: Side)(x:ℝ):Set (Config G n):= {u|flags x u=∅}
def primal(q:Clip)(n:Side)(β:ℝ)(x:ℝ)(U:Config group n):ℝ:= (Calm group n x).indicator (fun u=>Real.exp (-(β * basicP q u))) U
end YM.CF.Nova
end
#print axioms YM.CF.Vale.basicP
#print axioms YM.CF.Nova.primal
