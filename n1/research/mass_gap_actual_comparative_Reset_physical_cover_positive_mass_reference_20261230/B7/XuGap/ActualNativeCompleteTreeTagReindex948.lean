import XuGap.ActualStationaryCompleteTreeCylinder944
import Mathlib.Logic.Equiv.Fintype

/-! The literal complete retained SITE/BOND/TREE finite tag sum,
with its true (possibly nonuniform) per-site tree probabilities.
Reindex every retained factor together. -/
namespace XuGap.ActualNativeCompleteTreeTagReindex948
open scoped BigOperators
variable {Y Z E F H K A B T:Type*}
variable [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
variable [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
variable [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K]
variable [Fintype A] [Fintype B] [Fintype T]
noncomputable section

def completeTreeValue (s:Y→A→ℂ)(b:(Y→A)→E→B→ℂ)(t:H→T→ℂ)
    (f:(Y→A)→(E→B)→(H→T)→ℂ):ℂ:=
  ∑ i:Y→A,∑ j:E→B,∑ k:H→T,f i j k*(∏ y,s y (i y))*(∏ e,b i e (j e))*(∏ z,t z (k z))

theorem completeTreeValue_reindex (ey:Y≃Z)(ee:E≃F)(et:H≃K)
    (s:Y→A→ℂ)(s':Z→A→ℂ)
    (b:(Y→A)→E→B→ℂ)(b':(Z→A)→F→B→ℂ)
    (t:H→T→ℂ)(t':K→T→ℂ)
    (f:(Y→A)→(E→B)→(H→T)→ℂ)(f':(Z→A)→(F→B)→(K→T)→ℂ)
    (hs:∀ y a,s y a=s' (ey y) a)
    (hb:∀ i e j,b i e j=b' (fun z=>i (ey.symm z)) (ee e) j)
    (ht:∀ h a,t h a=t' (et h) a)
    (hf:∀ i j k,f i j k=f' (fun z=>i (ey.symm z))
      (fun e=>j (ee.symm e)) (fun z=>k (et.symm z))):
    completeTreeValue s b t f=completeTreeValue s' b' t' f':=by
  classical
  let eyi:=Equiv.arrowCongr ey (Equiv.refl A)
  let eej:=Equiv.arrowCongr ee (Equiv.refl B)
  let etk:=Equiv.arrowCongr et (Equiv.refl T)
  unfold completeTreeValue
  apply Fintype.sum_equiv eyi
  intro i
  apply Fintype.sum_equiv eej
  intro j
  apply Fintype.sum_equiv etk
  intro k
  change f i j k*(∏ y,s y (i y))*(∏ e,b i e (j e))*(∏ z,t z (k z))=
    f' (fun z=>i (ey.symm z)) (fun e=>j (ee.symm e)) (fun z=>k (et.symm z))*
      (∏ z,s' z (i (ey.symm z)))*(∏ e:F,b' (fun z=>i (ey.symm z)) e (j (ee.symm e)))*
      (∏ z:K,t' z (k (et.symm z)))
  rw [hf i j k]
  have h1:(∏ y,s y (i y))=(∏ z,s' z (i (ey.symm z))):=by
    apply Fintype.prod_equiv ey
    intro y
    simpa using hs y (i y)
  have h2:(∏ e,b i e (j e))=(∏ e:F,b' (fun z=>i (ey.symm z)) e (j (ee.symm e))):=by
    apply Fintype.prod_equiv ee
    intro e
    simpa using hb i e (j e)
  have h3:(∏ z,t z (k z))=(∏ z:K,t' z (k (et.symm z))):=by
    apply Fintype.prod_equiv et
    intro z
    simpa using ht z (k z)
  rw [h1,h2,h3]

end
end XuGap.ActualNativeCompleteTreeTagReindex948

#print axioms XuGap.ActualNativeCompleteTreeTagReindex948.completeTreeValue_reindex
