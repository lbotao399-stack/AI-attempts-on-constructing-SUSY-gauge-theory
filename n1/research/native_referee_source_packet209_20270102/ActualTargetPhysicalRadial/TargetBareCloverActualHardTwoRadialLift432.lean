import TargetBareCloverRadialDirectThin432

/-! The literal original two-link fermion pushdown on a local lifted
constant-curvature chart. `Paper.fermionLinks` below is its original
verbatim definition from the pinned Paper/Functional.lean. No global
periodic affine field or stationary Hessian is asserted. The conclusion
uses only the two actual stored physical link reads at each lifted site.
Do not coimport with the original full Paper.Functional graph. -/
namespace Paper
noncomputable section
/-- The link of the fermion: the product of the two gauge links from `2x+1` to `2x+3`. -/
def fermionLinks {N : ℕ+} (U : GaugeField (N*2)) : GaugeField N :=
  fun e => U (fineSite e.1,e.2) * U (fineSite e.1+unitStep e.2,e.2)
end
end Paper
namespace TargetBareClover
open Paper TargetReconstruction TargetReconstruction.BareTurned
open Matrix Complex
noncomputable section
variable {n:ℕ+}

def liftedMid (x:Lattice n)(y:Point) : Lattice n :=
  fun k=>x k + (y k:ZMod n.val)

def liftedHardFine (y:Point) : Point := fun k=>2*y k+1

theorem liftedHardFineSite (x:Lattice n)(y:Point) :
    seenPoint x (liftedHardFine y)=fineSite (liftedMid x y) := by
  funext k
  let z:=liftedMid x y k
  have h : (((x k).valMinAbs+y k:ℤ):ZMod n.val)=((z.val:ℤ):ZMod n.val) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    rfl
  obtain ⟨q,hq⟩:=(ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp h
  change (((2*(x k).valMinAbs+(2*y k+1):ℤ)):ZMod (n*2:ℕ+).val)=
    ((2*z.val+1:ℕ):ZMod (n*2:ℕ+).val)
  rw [←Int.cast_natCast,ZMod.intCast_eq_intCast_iff_dvd_sub]
  refine ⟨q,?_⟩
  rw [PNat.mul_coe,PNat.val_ofNat]
  push_cast
  linear_combination 2*hq

theorem liftedHardFineNext (x:Lattice n)(y:Point)(k:Fin 4) :
    seenPoint x (liftedHardFine y+displacement k true)=
      fineSite (liftedMid x y)+unitStep k := by
  rw [←liftedHardFineSite]
  funext j
  simp only [seenPoint,displacement,↓reduceIte,unitStep,Pi.add_apply]
  rw [←add_assoc,Int.cast_add]
  by_cases e:j=k
  · subst j
    rw [Pi.single_eq_same,Pi.single_eq_same,Int.cast_one]
  · rw [Pi.single_eq_of_ne e,Pi.single_eq_of_ne e,Int.cast_zero]

theorem radialHardPotential (i j k:Fin 4)(y:Point) :
    radialPotential i j (liftedHardFine y) k=2*radialPotential i j (y+1) k := by
  simp only [radialPotential,liftedHardFine,Pi.add_apply,Pi.one_apply,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_one]
  ring

theorem actualHardTwoRadialLift (U:GaugeField (n*2))(x:Lattice n)(y:Point)
    (i j k:Fin 4)(u:ℝ)
    (h0:seenLinks x U (liftedHardFine y,k)=radialLinks i j u (liftedHardFine y,k))
    (h1:seenLinks x U (liftedHardFine y+displacement k true,k)=
      radialLinks i j u (liftedHardFine y+displacement k true,k)) :
    fermionLinks U (liftedMid x y,k)=radialLinks i j (4*u) (y+1,k) := by
  change U (fineSite (liftedMid x y),k)*U (fineSite (liftedMid x y)+unitStep k,k)=_
  rw [←liftedHardFineNext,←liftedHardFineSite]
  change seenLinks x U (liftedHardFine y,k)*
    seenLinks x U (liftedHardFine y+displacement k true,k)=_
  rw [h0,h1]
  simp only [radialLinks,radialPhase_add,radialPotential_shift,radialHardPotential]
  have hz:radialPlane i j k k=0:=by simp [radialPlane,and_comm]
  rw [hz]
  simp
  congr 1
  ring
end
end TargetBareClover
#print axioms TargetBareClover.liftedHardFineSite
#print axioms TargetBareClover.actualHardTwoRadialLift
