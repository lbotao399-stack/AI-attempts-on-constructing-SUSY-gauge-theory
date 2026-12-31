import ActualHardTwoSignedFiberFlip432
import ActualFirstHardTwoOwnerInput432

/-! Actual hard positive parity cell is asymmetric. Signed physical
orientation must transform its local parent convention, not claim
raw positive-cell equivariance. Exact affine 2−y on flipped axes.
Source-only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
variable (N:ℕ+)

abbrev ActualHardParity:=Fin 4→Fin 2

def actualHardPhysicalParitySite (x:Paper.Lattice N)(e:ActualHardParity):
    Paper.Lattice (N*2):=
  fun i=>(2*(x i).val+1+(e i).val:ℕ)

/-- Actual positive hard parity cell parent including wrap at
x=N−1, parity1 (physical stored site zero). -/
theorem actualHardParityParent (x:Paper.Lattice N)(e:ActualHardParity):
    hardMidParent N (actualHardPhysicalParitySite N x e)=x:=by
  funext i
  unfold actualHardPhysicalParitySite hardMidParent
  have hN:0<N.val:=N.pos
  have hx:(x i).val<N.val:=(x i).val_lt
  have he:(e i).val<2:=(e i).isLt
  rw [ZMod.val_natCast]
  by_cases h:2*(x i).val+1+(e i).val<2*N.val
  · rw [Nat.mod_eq_of_lt (by change 2*(x i).val+1+(e i).val < N.val*2; omega)]
    have hq:(2*(x i).val+1+(e i).val+2*N.val-1)/2=(x i).val+N.val:=by omega
    simp [hq]
  · have hh:2*(x i).val+1+(e i).val=2*N.val:=by omega
    rw [hh]
    have hmod:(2*N.val)%(N*2).val=0:=by
      change (2*N.val)%(N.val*2)=0
      rw [mul_comm,Nat.mod_self]
    rw [hmod]
    simp only [zero_add]
    have heq:(2*N.val-1)/2=(x i).val:=by omega
    simp [heq]

/-- Midpoint physical affine flip about the odd reference node. -/
def actualHardMidFlip (mask:Fin 4→Bool)(x:Paper.Lattice N):Paper.Lattice N:=
  fun i=>if mask i then -x i else x i
def actualHardFineFlip (mask:Fin 4→Bool)(x:Paper.Lattice (N*2)):Paper.Lattice (N*2):=
  fun i=>if mask i then 2-x i else x i

def actualHardParityFlippedParent (mask:Fin 4→Bool)(x:Paper.Lattice N)(e:ActualHardParity):
    Paper.Lattice N:=
  fun i=>if mask i then -x i-(e i).val else x i

/-- Actual physical affine flip of y=2x+1+ε is represented using
parent −x−ε and same parity ε (if flipped), not −x.
The target native cut/ordinary parent proof must retain this. -/
theorem actualHardFlipParitySite (mask:Fin 4→Bool)(x:Paper.Lattice N)(e:ActualHardParity):
    actualHardFineFlip N mask (actualHardPhysicalParitySite N x e)=
      actualHardPhysicalParitySite N (actualHardParityFlippedParent N mask x e) e:=by
  funext i
  by_cases h:mask i=true
  · simp only [actualHardFineFlip,actualHardParityFlippedParent,actualHardPhysicalParitySite,h,if_true]
    -- Integer lift of the transformed MID coordinate, doubled,
    -- differs by a multiple of 2N from −2x−2ε.
    have hN:0<N.val:=N.pos
    have hm:(((x i).val:ℤ)+((e i).val:ℤ)+
        (((-x i-(e i).val:ZMod N.val).val):ℤ))%(N.val:ℤ)=0:=by
      apply Int.emod_eq_zero_of_dvd
      rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      simp
    have hz:(2:ZMod (N*2).val)*
        (((-x i-(e i).val:ZMod N.val).val):ZMod (N*2).val)=
          -(2:ZMod (N*2).val)*(x i).val-2*(e i).val:=by
      obtain ⟨k,hk⟩:=Int.dvd_of_emod_eq_zero hm
      have hk':(((((x i).val:ℤ)+((e i).val:ℤ)+
        (((-x i-(e i).val:ZMod N.val).val):ℤ))*2:ℤ):ZMod (N*2).val)=0:=by
        rw [hk]
        have hN2:(N.val:ZMod (N*2).val)*2=0:=by
          have h2:((N.val*2:ℕ):ZMod (N*2).val)=0:=ZMod.natCast_self _
          rw [Nat.cast_mul,Nat.cast_ofNat] at h2
          exact h2
        simp only [Int.cast_mul,Int.cast_natCast,Int.cast_ofNat]
        calc
          (N.val:ZMod (N*2).val)*(k:ZMod (N*2).val)*2
              = ((N.val:ZMod (N*2).val)*2)*(k:ZMod (N*2).val) := by ring
          _ = 0 := by rw [hN2,zero_mul]
      simp only [Int.cast_mul,Int.cast_add,Int.cast_natCast,Int.cast_ofNat] at hk'
      linear_combination hk'
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
    rw [hz]
    ring
  · simp [actualHardFineFlip,actualHardParityFlippedParent,actualHardPhysicalParitySite,h]

theorem actualHardPositiveParentFlip (mask:Fin 4→Bool)(x:Paper.Lattice N)(e:ActualHardParity):
    hardMidParent N (actualHardFineFlip N mask (actualHardPhysicalParitySite N x e))=
      actualHardParityFlippedParent N mask x e:=by
  rw [actualHardFlipParitySite,actualHardParityParent]

/-- Rotated local convention for genuine physical signed placement.
The flip is involutive on both grids, so use transformed parent
g π_h G^-1. This is exact even though π_h itself fails covariance. -/
def actualHardFlipLocalParent (mask:Fin 4→Bool)(y:Paper.Lattice (N*2)):Paper.Lattice N:=
  actualHardMidFlip N mask (hardMidParent N (actualHardFineFlip N mask y))

theorem actualHardFineFlip_involution(mask:Fin 4→Bool)(y:Paper.Lattice (N*2)):
    actualHardFineFlip N mask (actualHardFineFlip N mask y)=y:=by
  funext i
  cases h:mask i
  · simp [actualHardFineFlip,h]
  · simp [actualHardFineFlip,h]
    exact sub_sub_cancel _ _

theorem actualHardFlipLocalParent_covariant (mask:Fin 4→Bool)(y:Paper.Lattice (N*2)):
    actualHardFlipLocalParent N mask (actualHardFineFlip N mask y)=
      actualHardMidFlip N mask (hardMidParent N y):=by
  simp [actualHardFlipLocalParent,actualHardFineFlip_involution]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHardPositiveParentFlip
#print axioms Step17Source.Occupied.HardTwo.actualHardFlipLocalParent_covariant
