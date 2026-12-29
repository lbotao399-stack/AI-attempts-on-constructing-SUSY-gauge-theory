import XuGap.ActualStationaryNativeLocalTagLaw944
import Mathlib.Logic.Equiv.Fintype

/-! Exact local cylinder reindexing after the original raw tag marginal.
Same retained site and bond labels up to their actual finite chart
bijections, all physical retained probabilities and reads matched.
Different external tag counts do not enter. No relation of independently
generated complete histories is claimed. -/
noncomputable section
namespace XuGap.ActualStationaryLocalTagReindex944
open scoped BigOperators
variable {Y Z E F A B:Type*}
    [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    [Fintype A] [Fintype B]

def localTagValue (s:Y→A→ℂ) (b:(Y→A)→E→B→ℂ) (f:(Y→A)→(E→B)→ℂ):ℂ:=
  ∑ i:Y→A,∑ j:E→B,f i j*(∏ y,s y (i y))*(∏ e,b i e (j e))

theorem localTagValue_reindex (ey:Y≃Z) (ee:E≃F)
    (s:Y→A→ℂ) (s':Z→A→ℂ)
    (b:(Y→A)→E→B→ℂ) (b':(Z→A)→F→B→ℂ)
    (f:(Y→A)→(E→B)→ℂ) (f':(Z→A)→(F→B)→ℂ)
    (hs:∀ y a,s y a=s' (ey y) a)
    (hb:∀ i e j,b i e j=b' (fun z=>i (ey.symm z)) (ee e) j)
    (hf:∀ i j,f i j=f' (fun z=>i (ey.symm z)) (fun e=>j (ee.symm e))):
    localTagValue s b f=localTagValue s' b' f':=by
  classical
  let eyi:=Equiv.arrowCongr ey (Equiv.refl A)
  let eej:=Equiv.arrowCongr ee (Equiv.refl B)
  unfold localTagValue
  apply Fintype.sum_equiv eyi
  intro i
  change (∑ j:E→B,f i j*(∏ y,s y (i y))*(∏ e,b i e (j e)))=
    ∑ j:F→B,f' (fun z=>i (ey.symm z)) j*(∏ z,s' z (i (ey.symm z)))*
      (∏ e,b' (fun z=>i (ey.symm z)) e (j e))
  apply Fintype.sum_equiv eej
  intro j
  change f i j*(∏ y,s y (i y))*(∏ e,b i e (j e))=
    f' (fun z=>i (ey.symm z)) (fun e=>j (ee.symm e))*
      (∏ z,s' z (i (ey.symm z)))*
      (∏ e,b' (fun z=>i (ey.symm z)) e (j (ee.symm e)))
  rw [hf i j]
  have h1:(∏ y,s y (i y))=(∏ z,s' z (i (ey.symm z))):=by
    apply Fintype.prod_equiv ey
    intro y
    simpa using hs y (i y)
  have h2:(∏ e,b i e (j e))=(∏ e:F,b' (fun z=>i (ey.symm z)) e (j (ee.symm e))):=by
    apply Fintype.prod_equiv ee
    intro e
    simpa using hb i e (j e)
  rw [h1,h2]

end XuGap.ActualStationaryLocalTagReindex944
end
#print axioms XuGap.ActualStationaryLocalTagReindex944.localTagValue_reindex

