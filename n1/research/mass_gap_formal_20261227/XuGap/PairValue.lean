import XuGap.SeparatedSite

/-!
# Two ordered Euclidean insertions against an arbitrary test

The sign involution acts on the first insertion only. The identities
also work when a tested form vanishes identically on one parity.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {V : Type} [AddCommGroup V] [Module ℂ V]

abbrev PairValue (V : Type) [AddCommGroup V] [Module ℂ V] := V →ₗ[ℂ] V →ₗ[ℂ] ℂ

variable (L : PairValue V) (s a d b : V)

def pairSum := L a s + L s a

def pairDiff := L d s - L s d

def pairCurl := L b s - L s b + (L d a + L a d)

def pairDrift (D : Module.End ℂ V) (v w : V) := L (D v) w - L v (D w)

def pairCharge (p q : Module.End ℂ V) (v w : V) := L (q v) w + L (p v) (q w)

def pairCenter (P : Module.End ℂ V) (v w : V) := L (P v) w + L v (P w)

theorem pair_first {p q P : Module.End ℂ V} (hs : p s = s) (hq : q s = 0)
    (h : q a = P s) : pairCharge L p q a s + pairCharge L p q s a = pairCenter L P s s := by
  simp only [pairCharge,pairCenter,hq,hs,h,map_zero,LinearMap.zero_apply,add_zero,zero_add]

theorem pair_displacement {p q P D : Module.End ℂ V} (hs : p s = s)
    (ha : p a = -a) (hd : p d = -d)
    (hq : q s = 0) (hu : q a = P s) (hv : q d = D s) (hb : D a = P d + q b) :
    pairDrift L D a s + pairDrift L D s a =
      (pairCenter L P d s - pairCenter L P s d) +
      ((pairCharge L p q b s - pairCharge L p q s b) +
        (pairCharge L p q d a + pairCharge L p q a d)) := by
  simp only [pairDrift,pairCenter,pairCharge,hs,ha,hd,hq,hu,hv,hb,
    map_add,map_neg,map_zero,LinearMap.add_apply,LinearMap.neg_apply,LinearMap.zero_apply]
  abel

#print axioms XuGap.pair_first
#print axioms XuGap.pair_displacement

end XuGap
