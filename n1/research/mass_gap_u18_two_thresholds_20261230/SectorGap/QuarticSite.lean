import SectorGap.QuarticTrace

/-! # Four local gluinos before averaging over links -/

noncomputable section
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap LatticeDag.Ordered LatticeDag.Exchange
namespace SectorGap.LocalOrder.Quartic

def pf (p q r s : Index) :=
  link p q * link r s - link p r * link q s + link p s * link q r

variable {n : ℕ} (x : Site n)

def gen (p : Index) : Obs n := FreeAlgebra.ι ℂ (x,p)
def product (p q r s : Index) := gen x p * (gen x q * (gen x r * gen x s))

def lower (p q r s : Index) :=
  link p q • (gen x r * gen x s) - link p r • (gen x q * gen x s) +
  link p s • (gen x q * gen x r) + link q r • (gen x p * gen x s) -
  link q s • (gen x p * gen x r) + link r s • (gen x p * gen x q)

theorem local_contact (p q : Index) : contact (x,p) (x,q) = link p q := by
  simp [contact,charge,liftSpin,link]

variable [NeZero n]

theorem ordered_pair (p q : Index) :
    order (gen x p * gen x q) = gen x p * gen x q - link p q • (1 : Obs n) := by
  rw [gen,gen,pair,local_contact]

theorem ordered_lower (p q r s : Index) :
    order (lower x p q r s) = lower x p q r s - (2 * pf p q r s) • (1 : Obs n) := by
  simp only [lower,pf,map_add,map_sub,map_smul,ordered_pair]
  module

set_option maxHeartbeats 1000000 in
theorem ordered_product (p q r s : Index) :
    order (product x p q r s) =
      product x p q r s - lower x p q r s + pf p q r s • (1 : Obs n) := by
  have h := monomial [(x,p),(x,q),(x,r),(x,s)]
  simp [mon_cons,mon_nil,orderWord,Fin.sum_univ_three,Fin.sum_univ_two,Fin.sum_univ_one,
    local_contact] at h
  unfold product lower pf gen
  rw [h]
  simp only [mul_sub,mul_add,mul_smul_comm,mul_one,mul_neg]
  module

theorem corrected (p q r s : Index) :
    order (product x p q r s + lower x p q r s) =
      product x p q r s - pf p q r s • (1 : Obs n) := by
  rw [map_add,ordered_product,ordered_lower]
  module

end SectorGap.LocalOrder.Quartic

#print axioms SectorGap.LocalOrder.Quartic.local_contact
#print axioms SectorGap.LocalOrder.Quartic.ordered_pair
#print axioms SectorGap.LocalOrder.Quartic.ordered_lower
#print axioms SectorGap.LocalOrder.Quartic.ordered_product
#print axioms SectorGap.LocalOrder.Quartic.corrected
