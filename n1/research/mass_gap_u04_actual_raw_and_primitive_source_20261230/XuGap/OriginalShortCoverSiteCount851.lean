import XuGap.OriginalShortReadHit851
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
namespace XuGap.NativeSchwartz
noncomputable section
variable {I:Type*}[Fintype I]
/-- The literal shortest signed cover displacement is injective on
periodic sites at fixed anchor. Exact four-dimensional shell count
comes from these actual representatives, not from infinite images. -/
theorem originalShortCoverSiteCount851
    (v:I→Fin 4→ℤ)(hv:Function.Injective v)(d:I→ℕ)
    (h:∀ i a, -(d i:ℤ)≤v i a ∧ v i a≤(d i:ℤ))(n:ℕ):
    (Finset.univ.filter (fun i=>d i=n)).card≤(2*n+1)^4:=by
  classical
  let S:= {i:I // d i=n}
  let f:S→Fin 4→Fin (2*n+1):=fun i a=>
    ⟨(v i a+(n:ℤ)).toNat,by
      have hi:=i.property
      have hh:=h i a
      rw [hi] at hh
      omega⟩
  have hf:Function.Injective f:=by
    intro i j hij
    apply Subtype.ext
    apply hv
    funext a
    have he:=congrArg (fun z:Fin 4→Fin (2*n+1)=>(z a).val) hij
    change (v i a+(n:ℤ)).toNat=(v j a+(n:ℤ)).toNat at he
    have hi:=h i a
    have hj:=h j a
    rw [i.property] at hi
    rw [j.property] at hj
    omega
  have hc:=Fintype.card_le_of_injective f hf
  simpa [S,Fintype.card_pi,Fintype.card_subtype] using hc
#print axioms originalShortCoverSiteCount851
end
end XuGap.NativeSchwartz
