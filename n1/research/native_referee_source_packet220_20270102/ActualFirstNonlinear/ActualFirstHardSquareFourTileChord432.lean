import OriginalActualNativeQuaternionChord851
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import OriginalActualNativeAdditiveAxialCurl851

/-! Four exact adjacent positive square swaps on one raw physical
2×2 hard square. All four tiles counted once; no area factor
from a path product expansion. -/
namespace Step17Source.Occupied.HardTwo
noncomputable section
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeQuaternionChord851
  XuGap.ActualNativeAdditiveAxialCurl851
open scoped Matrix
variable {n:ℕ}[NeZero n]
theorem actualFirstHardChordConj432 (u a:SU2):chord (a*u*a⁻¹)=chord u:=by
  unfold chord traceReal
  rw [fund_mul,fund_mul,fund_inv,Matrix.trace_mul_comm,←Matrix.mul_assoc,fund_unitaryL,Matrix.one_mul]


def actualFirstHardPositivePath432(U:Config n)(x:Site n):List (Fin 4)→SU2
  | []=>1
  | i::p=>U (x,i)*actualFirstHardPositivePath432 U (advance x i) p

theorem actualFirstHardPositiveSwapTail432(U:Config n)(x:Site n)(i j:Fin 4)(p:List (Fin 4)):
    actualFirstHardPositivePath432 U x (i::j::p)*
      (actualFirstHardPositivePath432 U x (j::i::p))⁻¹=plaquetteGroup U x i j:=by
  simp only [actualFirstHardPositivePath432,advance_comm x j i,plaquetteGroup]
  group

theorem actualFirstHardPositivePrefixRelative432(U:Config n)(x:Site n)(i:Fin 4)(p q:List (Fin 4)):
    actualFirstHardPositivePath432 U x (i::p)*
      (actualFirstHardPositivePath432 U x (i::q))⁻¹=
    U (x,i)*(actualFirstHardPositivePath432 U (advance x i) p*
      (actualFirstHardPositivePath432 U (advance x i) q)⁻¹)*(U (x,i))⁻¹:=by
  simp only [actualFirstHardPositivePath432]
  group

theorem actualFirstHardRelativeChordTriangle432(a b c:SU2):
    chord (a*c⁻¹)≤chord (a*b⁻¹)+chord (b*c⁻¹):=by
  have h:(a*b⁻¹)*(b*c⁻¹)=a*c⁻¹:=by group
  rw [←h]
  exact nativeChordMul _ _

theorem actualFirstHardSquareFourTileChord432(U:Config n)(x:Site n)(i j:Fin 4):
    chord (actualFirstHardPositivePath432 U x [i,i,j,j]*
      (actualFirstHardPositivePath432 U x [j,j,i,i])⁻¹)≤
    chord (plaquetteGroup U x i j)+
      chord (plaquetteGroup U (advance x i) i j)+
      chord (plaquetteGroup U (advance x j) i j)+
      chord (plaquetteGroup U (advance (advance x i) j) i j):=by
  let P:=actualFirstHardPositivePath432 U x
  have h1:chord (P [j,i,j,i]*(P [j,j,i,i])⁻¹)=chord (plaquetteGroup U (advance x j) i j):=by
    dsimp [P]
    rw [actualFirstHardPositivePrefixRelative432,actualFirstHardPositiveSwapTail432,actualFirstHardChordConj432]
  have h2:chord (P [i,j,j,i]*(P [j,i,j,i])⁻¹)=chord (plaquetteGroup U x i j):=by
    dsimp [P]
    rw [actualFirstHardPositiveSwapTail432]
  have h3:chord (P [i,j,i,j]*(P [i,j,j,i])⁻¹)=chord (plaquetteGroup U (advance (advance x i) j) i j):=by
    dsimp [P]
    rw [actualFirstHardPositivePrefixRelative432,actualFirstHardChordConj432,
      actualFirstHardPositivePrefixRelative432,actualFirstHardPositiveSwapTail432,actualFirstHardChordConj432]
  have h4:chord (P [i,i,j,j]*(P [i,j,i,j])⁻¹)=chord (plaquetteGroup U (advance x i) i j):=by
    dsimp [P]
    rw [actualFirstHardPositivePrefixRelative432,actualFirstHardPositiveSwapTail432,actualFirstHardChordConj432]
  have ha:=actualFirstHardRelativeChordTriangle432 (P [i,i,j,j]) (P [i,j,i,j]) (P [j,j,i,i])
  have hb:=actualFirstHardRelativeChordTriangle432 (P [i,j,i,j]) (P [i,j,j,i]) (P [j,j,i,i])
  have hc:=actualFirstHardRelativeChordTriangle432 (P [i,j,j,i]) (P [j,i,j,i]) (P [j,j,i,i])
  change chord (P [i,i,j,j]*(P [j,j,i,i])⁻¹)≤_
  linarith

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstHardSquareFourTileChord432
