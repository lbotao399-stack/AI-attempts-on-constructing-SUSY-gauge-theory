import Step05ActualNativeNumberedTensorForce432
import Step05ActualNativeTensorPinnedSubstitution432

/-! Exact original cubic force as an internal pinned slot and two
remaining numbered slots. The finite equivalence is the literal
three slot placements; no assumption of symmetric coefficients
and no hidden factor. This is the force used by original C4 exchange. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators
variable {R I:Type}[Fintype R][Fintype I][DecidableEq I]

def rawTopNativeCubicForceInsert432(s:Fin 3)(i j k:I):Fin 3→I:=
  Fin.insertNth s i (fun t:Fin 2=>if t.val=0 then j else k)

def rawTopNativeCubicPinnedForceTensor432(T:R→(Fin 3→I)→ℝ)(r:R)(i j k:I):ℝ:=
  ∑s:Fin 3,T r (rawTopNativeCubicForceInsert432 s i j k)

theorem rawTopNativeCubicForceInsertOwn432(s:Fin 3)(i j k:I):
    rawTopNativeCubicForceInsert432 s i j k s=i:=by
  simp [rawTopNativeCubicForceInsert432]

theorem rawTopNativeCubicForceScalarRest432(s:Fin 3)(i j k:I)(v:I→ℝ):
    ∏t∈(Finset.univ:Finset (Fin 3)).erase s,v (rawTopNativeCubicForceInsert432 s i j k t)=v j*v k:=by
  have hmap:(Finset.univ:Finset (Fin 3)).erase s=(Finset.univ:Finset (Fin 2)).map s.succAboveEmb:=by
    ext t
    simp [Fin.exists_succAbove_eq_iff,Ne.symm]
  rw [hmap,Finset.prod_map]
  simp [rawTopNativeCubicForceInsert432,Fin.insertNth_apply_succAbove,Fin.prod_univ_two]

theorem rawTopNativeCubicForceKernel432(T:R→(Fin 3→I)→ℝ)(v:I→ℝ)(i:I):
    rawTopNativeTensorForce432 T v i=
      ∑r:R,∑j:I,∑k:I,rawTopNativeCubicPinnedForceTensor432 T r i j k*v j*v k:=by
  classical
  unfold rawTopNativeTensorForce432 rawTopNativeCubicPinnedForceTensor432
  apply Finset.sum_congr rfl
  intro r _
  have hSlot(s:Fin 3):
      (∑q:Fin 3→I,if q s=i then T r q*∏t∈Finset.univ.erase s,v (q t) else 0)=
      ∑j:I,∑k:I,T r (rawTopNativeCubicForceInsert432 s i j k)*v j*v k:=by
    let E:(I×I)≃{q:Fin 3→I//q s=i}:={
      toFun:=fun u=>⟨rawTopNativeCubicForceInsert432 s i u.1 u.2,rawTopNativeCubicForceInsertOwn432 s i u.1 u.2⟩
      invFun:=fun q=>(q.1 (s.succAbove 0),q.1 (s.succAbove 1))
      left_inv:=by
        intro u
        rcases u with ⟨j,k⟩
        simp [rawTopNativeCubicForceInsert432,Fin.insertNth_apply_succAbove]
      right_inv:=by
        intro q
        apply Subtype.ext
        change rawTopNativeCubicForceInsert432 s i (q.1 (s.succAbove 0)) (q.1 (s.succAbove 1))=q.1
        unfold rawTopNativeCubicForceInsert432
        apply (Fin.insertNth_eq_iff).mpr
        refine ⟨q.2.symm,?_⟩
        funext a
        fin_cases a <;>rfl }
    have he:=Fintype.sum_equiv E
      (fun u:I×I=>T r (rawTopNativeCubicForceInsert432 s i u.1 u.2)*v u.1*v u.2)
      (fun q:{q:Fin 3→I//q s=i}=>T r q.1*∏t∈Finset.univ.erase s,v (q.1 t))
      (fun u=>by
        change T r (rawTopNativeCubicForceInsert432 s i u.1 u.2)*v u.1*v u.2=
          T r (rawTopNativeCubicForceInsert432 s i u.1 u.2)*∏t∈Finset.univ.erase s,v (rawTopNativeCubicForceInsert432 s i u.1 u.2 t)
        rw [rawTopNativeCubicForceScalarRest432];ring)
    rw [Fintype.sum_prod_type] at he
    rw [he,←Finset.sum_filter,←Finset.sum_coe_sort]
    let U:{q:Fin 3→I//q∈Finset.univ.filter (fun q:Fin 3→I=>q s=i)}≃{q:Fin 3→I//q s=i}:=
      Equiv.subtypeEquivRight (fun _=>by simp)
    apply Fintype.sum_equiv U
    intro q
    rfl
  calc
    _=∑s:Fin 3,∑q:Fin 3→I,if q s=i then T r q*∏t∈Finset.univ.erase s,v (q t) else 0:=Finset.sum_comm
    _=∑s:Fin 3,∑j:I,∑k:I,T r (rawTopNativeCubicForceInsert432 s i j k)*v j*v k:=Finset.sum_congr rfl (fun s _=>hSlot s)
    _=∑j:I,∑s:Fin 3,∑k:I,T r (rawTopNativeCubicForceInsert432 s i j k)*v j*v k:=Finset.sum_comm
    _=∑j:I,∑k:I,∑s:Fin 3,T r (rawTopNativeCubicForceInsert432 s i j k)*v j*v k:=by
      apply Finset.sum_congr rfl;intro j _;rw [Finset.sum_comm]
    _=_:=by simp_rw [Finset.sum_mul]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeCubicForceKernel432
