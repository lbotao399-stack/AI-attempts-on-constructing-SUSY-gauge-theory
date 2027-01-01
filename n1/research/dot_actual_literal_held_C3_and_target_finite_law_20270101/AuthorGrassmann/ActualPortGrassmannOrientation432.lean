import ActualPortGrassmannTop432

/-! The scalar relating the native Fock top component to the Berezin
top functional is a sign: the actual ordered CAR inserts each basis
coordinate exactly once. This sign is independent of the gauge field. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix
noncomputable section
set_option maxHeartbeats 800000
variable {n:Type*}[LinearOrder n][Fintype n]

theorem actualPortPutList432 (l:List n)(h:l.Nodup):
    ∃ a:ℂ,a*a=1∧acts (l.map put).prod (vacuum n)=a•basisKet l.toFinset:=by
  induction l with
  | nil => exact ⟨1,by simp,by simp [vacuum,act_one]⟩
  | cons i l ih =>
    have h1:i∉l.toFinset:=by simpa using (List.nodup_cons.mp h).1
    obtain ⟨a,ha,hv⟩:=ih (List.nodup_cons.mp h).2
    refine ⟨a*parity i l.toFinset,?_,?_⟩
    · rw [mul_mul_mul_comm,ha,parity_sq,one_mul]
    · simp only [List.map_cons,List.prod_cons,List.toFinset_cons,act_mul,hv,act_smul]
      rw [map_smul,put_act,if_neg h1,smul_smul]

theorem actualPortOrientationSign432 :
    actualPortOrientationLight432 (n:=n)*actualPortOrientationLight432 (n:=n)=1:=by
  let e:=Fintype.equivFin n
  let l:List n:=List.ofFn e.symm
  have hl:l.Nodup:=List.nodup_ofFn_ofInjective e.symm.injective
  have hall:l.toFinset=Finset.univ:=by
    ext i
    simp [l,List.mem_ofFn]
    exact e.symm.surjective i
  obtain ⟨a,ha,hv⟩:=actualPortPutList432 l hl
  have htop:actualPortOrientationLight432 (n:=n)=a:=by
    unfold actualPortOrientationLight432 actualPortTopFunctional432
    simp only [LinearMap.coe_mk,AddHom.coe_mk,ExteriorAlgebra.ιMulti_apply,Module.Basis.reindex_apply,Pi.basisFun_apply]
    change (acts (actualPortCreationAlg432 ((List.ofFn fun i=>actualPortGrassGen432 (e.symm i)).prod)) (vacuum n)).ofLp Finset.univ=_
    rw [map_list_prod]
    have hmap:(List.ofFn fun i=>actualPortGrassGen432 (e.symm i)).map actualPortCreationAlg432=l.map put:=by
      simp [List.map_ofFn,l,actualPortCreationGen432]
      funext i
      exact actualPortCreationGen432 (e.symm i)
    rw [hmap,hv,hall]
    simp
  rw [htop,ha]

theorem actualPortFockGaussianTop432 (C:Op n):
    (pairWave C).ofLp Finset.univ=
      actualPortOrientationLight432 (n:=n)*actualPortBerezinLight432 (actualPortGrassGaussian432 C):=by
  rw [←actualPortCreationGaussian432]
  have h:=congrArg (fun f:actualPortGrass432 n→ₗ[ℂ]ℂ=>f (actualPortGrassGaussian432 C)) actualPortTopFunctionalBerezin432
  exact h

end
end Paper
#print axioms Paper.actualPortOrientationSign432
#print axioms Paper.actualPortFockGaussianTop432
