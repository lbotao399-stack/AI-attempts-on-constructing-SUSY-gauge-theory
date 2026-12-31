import SectorGap.ContactBridge
import LatticeGap.Checks.Bilinear
import XuGap.ActualMicroscopicRowsU01

/-!
# First nonconstant self-contraction

Use the 0,1 block of the original charge matrix. The expressions
are in the free algebra, before any use of antisymmetry or integration.
-/

noncomputable section
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open LatticeGap LatticeDag.Ordered LatticeDag.Exchange
namespace SectorGap.LocalOrder.Square

variable {n : ℕ} (x : Site n)

def up (a : Fin 3) : Slot n := (x,0,a)
def dn (a : Fin 3) : Slot n := (x,1,a)
def A (a : Fin 3) := FreeAlgebra.ι ℂ (up x a)
def B (a : Fin 3) := FreeAlgebra.ι ℂ (dn x a)
def J (a : Fin 3) := A x a * B x a
def K (a : Fin 3) := B x a * A x a

theorem same_up (a b : Fin 3) : contact (up x a) (up x b) = 0 := by
  simp [contact,charge,liftSpin,up,chargeSpin_literal]

theorem same_dn (a b : Fin 3) : contact (dn x a) (dn x b) = 0 := by
  simp [contact,charge,liftSpin,dn,chargeSpin_literal]

theorem forward (a b : Fin 3) :
    contact (up x a) (dn x b) = if a = b then -1 else 0 := by
  simp [contact,charge,liftSpin,up,dn,chargeSpin_literal]

theorem backward (a b : Fin 3) :
    contact (dn x a) (up x b) = if a = b then 1 else 0 := by
  simp [contact,charge,liftSpin,up,dn,chargeSpin_literal]

variable [NeZero n]

theorem first (a : Fin 3) : order (J x a) = J x a + 1 := by
  simp [J,A,B,pair,forward]

theorem second (a : Fin 3) : order (K x a) = K x a - 1 := by
  simp [K,A,B,pair,backward]

set_option maxHeartbeats 800000 in
theorem double (a : Fin 3) :
    order (J x a * J x a) = J x a * J x a + J x a + K x a := by
  have h := monomial [up x a,dn x a,up x a,dn x a]
  simp [mon_cons,mon_nil,orderWord,Fin.sum_univ_three,Fin.sum_univ_two,
    Fin.sum_univ_one,forward,backward,same_up,same_dn,mul_assoc] at h
  unfold J K A B
  rw [mul_assoc,h]
  noncomm_ring

set_option maxHeartbeats 800000 in
theorem separate (a b : Fin 3) (d : a ≠ b) :
    order (J x a * J x b) = J x a * J x b + J x a + J x b + 1 := by
  have h := monomial [up x a,dn x a,up x b,dn x b]
  simp [mon_cons,mon_nil,orderWord,Fin.sum_univ_three,Fin.sum_univ_two,
    Fin.sum_univ_one,forward,backward,same_up,same_dn,d,d.symm,mul_assoc] at h
  unfold J A B
  rw [mul_assoc,h]
  noncomm_ring

end SectorGap.LocalOrder.Square

#print axioms SectorGap.LocalOrder.Square.same_up
#print axioms SectorGap.LocalOrder.Square.same_dn
#print axioms SectorGap.LocalOrder.Square.forward
#print axioms SectorGap.LocalOrder.Square.backward
#print axioms SectorGap.LocalOrder.Square.first
#print axioms SectorGap.LocalOrder.Square.second
#print axioms SectorGap.LocalOrder.Square.double
#print axioms SectorGap.LocalOrder.Square.separate
