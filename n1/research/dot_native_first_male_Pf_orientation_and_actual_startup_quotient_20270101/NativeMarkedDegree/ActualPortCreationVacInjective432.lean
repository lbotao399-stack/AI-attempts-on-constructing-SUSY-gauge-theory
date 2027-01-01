import ActualPortGrassmannOrientation432
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
/-! The entire finite exterior algebra embeds into the actual native Fock
vacuum realization. Each actual ordered exterior basis maps to its
literal occupation ket with a fixed sign. This permits transporting
zero projected pair terms back to actual exterior polynomials. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
variable {n:Type*}[Fintype n][LinearOrder n]
set_option maxHeartbeats 800000

def actualPortCreationVac432 : actualPortGrass432 n→ₗ[ℂ] Wave n where
  toFun x:=acts (actualPortCreationAlg432 x) (vacuum n)
  map_add' x y:=by rw [map_add,act_add]
  map_smul' a x:=by rw [map_smul,act_smul];rfl

theorem actualPortCreationVacBasis432(s:Finset n):∃ a:ℂ,a*a=1∧
    actualPortCreationVac432 ((Pi.basisFun ℂ n).ExteriorAlgebra s)=a•basisKet s:=by
  let t:Set.powersetCard n s.card:=⟨s,rfl⟩
  let e:=Set.powersetCard.ofFinEmbEquiv.symm t
  let l:List n:=List.ofFn e
  have hl:l.Nodup:=List.nodup_ofFn_ofInjective e.injective
  have hls:l.toFinset=s:=by
    ext i
    simp only [List.mem_toFinset,List.mem_ofFn,l]
    exact Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem t i
  obtain ⟨a,ha,hv⟩:=actualPortPutList432 l hl
  refine ⟨a,ha,?_⟩
  rw [ExteriorAlgebra.basis_apply_ofCard (Pi.basisFun ℂ n) rfl]
  change (acts (actualPortCreationAlg432 (ExteriorAlgebra.ιMulti ℂ s.card ((Pi.basisFun ℂ n) ∘ e))) (vacuum n))=_
  rw [ExteriorAlgebra.ιMulti_apply,map_list_prod]
  have hmap:(List.ofFn (fun i=>ExteriorAlgebra.ι ℂ ((Pi.basisFun ℂ n) (e i)))).map actualPortCreationAlg432=l.map put:=by
    simp [List.map_ofFn,l,Pi.basisFun_apply]
    funext i
    exact actualPortCreationGen432 (e i)
  change acts ((List.ofFn (fun i=>ExteriorAlgebra.ι ℂ ((Pi.basisFun ℂ n) (e i)))).map actualPortCreationAlg432).prod (vacuum n)=_
  rw [hmap,hv,hls]

theorem actualPortCreationVacZero432(x:actualPortGrass432 n)(hx:actualPortCreationVac432 x=0):x=0:=by
  classical
  let b:Module.Basis (Finset n) ℂ (actualPortGrass432 n):=(Pi.basisFun ℂ n).ExteriorAlgebra
  choose a ha hb using (fun s:Finset n=>actualPortCreationVacBasis432 s)
  have hh:actualPortCreationVac432 (∑ s:Finset n,(b.repr x s) • b s)=0:=by rw [b.sum_repr,hx]
  rw [map_sum] at hh
  simp only [map_smul] at hh
  have hz:∀s:Finset n,b.repr x s=0:=by
    intro s
    have hs:=congrArg (fun w:Wave n=>w.ofLp s) hh
    simp only [WithLp.ofLp_sum,Finset.sum_apply,WithLp.ofLp_smul,Pi.smul_apply,WithLp.ofLp_zero,Pi.zero_apply] at hs
    rw [Finset.sum_eq_single s] at hs
    · change b.repr x s*(actualPortCreationVac432 (b s)).ofLp s=0 at hs
      rw [show actualPortCreationVac432 (b s)=a s•basisKet s from hb s] at hs
      simp [basisKet] at hs
      exact hs.resolve_right (by intro hh;have h:=ha s;rw [hh,zero_mul] at h;exact zero_ne_one h)
    · intro t ht hts
      rw [show actualPortCreationVac432 (b t)=a t•basisKet t from hb t]
      simp [basisKet,hts,Ne.symm hts]
    · simp
  apply b.repr.injective
  ext s
  simp [hz s]

theorem actualPortCreationVacInjective432 : Function.Injective (actualPortCreationVac432 (n:=n)):=by
  intro x y h
  apply sub_eq_zero.mp
  apply actualPortCreationVacZero432
  rw [map_sub,h,sub_self]
end
end Paper
#print axioms Paper.actualPortCreationVacBasis432
#print axioms Paper.actualPortCreationVacInjective432
