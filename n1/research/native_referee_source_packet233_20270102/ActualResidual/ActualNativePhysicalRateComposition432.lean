import ActualNativeStrengthenedWeightAlgebra432
import ActualNativePhysicalCompressionProductReach432
namespace Step17Source.Occupied.Marked
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {m0:ℕ}[NeZero m0]{I J K Read:Type}
variable {A:ActualCountableColorPath I J Read}{B:ActualCountableColorPath J K Read}
    {f:I→NativeSite m0}{g:J→NativeSite m0}{h:K→NativeSite m0}{s:Read→NativeSite m0}{a:ℝ}

def actualNativePhysicalStrongWeight432 (u:ActualNativePhysicalPathReach432 A f g s a)(ν:ℝ):
    ActualCountableColorPath I J Read:=
  actualNativeStrengthenedWeight432 A (fun i j p=>(u.len i j p:ℝ)) ν

namespace ActualNativePhysicalStrongWeight432
theorem mul (u:ActualNativePhysicalPathReach432 A f g s a)(v:ActualNativePhysicalPathReach432 B g h s a)(ν:ℝ):
    actualNativePhysicalStrongWeight432 (u.mul v) ν=
      (actualNativePhysicalStrongWeight432 u ν).mul (actualNativePhysicalStrongWeight432 v ν):=by
  simpa only [actualNativePhysicalStrongWeight432,ActualNativePhysicalPathReach432.mul,Nat.cast_add] using
    actualNativeStrengthenedWeightMul432 A B (fun i j p=>(u.len i j p:ℝ)) (fun i j p=>(v.len i j p:ℝ)) ν

theorem add {D:ActualCountableColorPath I J Read}(u:ActualNativePhysicalPathReach432 A f g s a)
    (v:ActualNativePhysicalPathReach432 D f g s a)(ν:ℝ):
    actualNativePhysicalStrongWeight432 (u.add v) ν=
      (actualNativePhysicalStrongWeight432 u ν).add (actualNativePhysicalStrongWeight432 v ν):=by
  unfold actualNativePhysicalStrongWeight432
  rw [show (fun i j p=>((u.add v).len i j p:ℝ))=(fun i j p=>Sum.elim
    (fun q=>(u.len i j q:ℝ)) (fun q=>(v.len i j q:ℝ)) p) by funext i j p;cases p <;> rfl]
  exact actualNativeStrengthenedWeightAdd432 A D _ _ ν

theorem adj (u:ActualNativePhysicalPathReach432 A f g s a)(ν:ℝ):
    actualNativePhysicalStrongWeight432 u.adj ν=(actualNativePhysicalStrongWeight432 u ν).adj:=rfl

theorem scale (u:ActualNativePhysicalPathReach432 A f g s a)(ν:ℝ)(z:ℂ):
    actualNativePhysicalStrongWeight432 (u.scale z) ν=(actualNativePhysicalStrongWeight432 u ν).scale z:=rfl

theorem one [DecidableEq I](f:I→NativeSite m0)(s:Read→NativeSite m0)(a ν:ℝ):
    actualNativePhysicalStrongWeight432 (ActualNativePhysicalPathReach432.one f s a) ν=ActualCountableColorPath.one:=by
  unfold actualNativePhysicalStrongWeight432
  have he:(fun i j p=>((ActualNativePhysicalPathReach432.one f s a).len i j p:ℝ))=(fun (_ _:I) (_:Unit)=>0):=by funext i j p;norm_num [ActualNativePhysicalPathReach432.one]
  rw [he]
  exact actualNativeStrengthenedWeightOne432 (I:=I) (Read:=Read) ν

theorem pow [DecidableEq I]{D:ActualCountableColorPath I I Read}
    (u:ActualNativePhysicalPathReach432 D f f s a)(ν:ℝ):∀k,
    actualNativePhysicalStrongWeight432 (u.pow k) ν=(actualNativePhysicalStrongWeight432 u ν).pow k:=by
  intro k
  induction k with
  | zero=>exact one f s a ν
  | succ k ih=>
    change actualNativePhysicalStrongWeight432 (u.mul (u.pow k)) ν=_
    rw [mul,ih]
    rfl

theorem series(c:ℕ→ℂ){V:ℕ→ActualCountableColorPath I J Read}
    (u:∀k,ActualNativePhysicalPathReach432 (V k) f g s a)(ν:ℝ):
    actualNativePhysicalStrongWeight432 (ActualNativePhysicalPathReach432.series c u) ν=
      ActualCountableColorPath.series c (fun k=>actualNativePhysicalStrongWeight432 (u k) ν):=rfl
end ActualNativePhysicalStrongWeight432
#print axioms ActualNativePhysicalStrongWeight432.mul
#print axioms ActualNativePhysicalStrongWeight432.add
#print axioms ActualNativePhysicalStrongWeight432.pow
#print axioms ActualNativePhysicalStrongWeight432.series
end
end Step17Source.Occupied.Marked
