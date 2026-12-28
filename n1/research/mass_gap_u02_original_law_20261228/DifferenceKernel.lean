import XuGap.TwoProjections

/-!
# Split the kernel of the difference, keeping both chiralities
-/

noncomputable section
open Matrix Module
namespace XuGap

structure ProjectionPair (I : Type*) [Fintype I] where
  P : CBlock I
  Q : CBlock I
  starP : Pᴴ = P
  starQ : Qᴴ = Q
  sqP : P * P = P
  sqQ : Q * Q = Q

variable {I : Type*} [Fintype I] (T : ProjectionPair I)

def ProjectionPair.both : Submodule ℂ (I → ℂ) :=
  LinearMap.range T.P.mulVecLin ⊓ LinearMap.range T.Q.mulVecLin

def ProjectionPair.neither : Submodule ℂ (I → ℂ) :=
  LinearMap.ker T.P.mulVecLin ⊓ LinearMap.ker T.Q.mulVecLin

theorem projection_range_iff {P : CBlock I} (hp : P * P = P) (v : I → ℂ) :
    v ∈ LinearMap.range P.mulVecLin ↔ P *ᵥ v = v := by
  constructor
  · rintro ⟨x,rfl⟩
    rw [mulVecLin_apply,mulVec_mulVec,hp]
  intro hv
  exact ⟨v,hv⟩

theorem ProjectionPair.both_iff (v : I → ℂ) :
    v ∈ T.both ↔ T.P *ᵥ v = v ∧ T.Q *ᵥ v = v := by
  rw [ProjectionPair.both,Submodule.mem_inf,projection_range_iff T.sqP,projection_range_iff T.sqQ]

theorem ProjectionPair.neither_iff (v : I → ℂ) :
    v ∈ T.neither ↔ T.P *ᵥ v = 0 ∧ T.Q *ᵥ v = 0 := Iff.rfl

theorem ProjectionPair.disjoint : Disjoint T.both T.neither := by
  apply Submodule.disjoint_def.mpr
  intro v hp hm
  exact ((T.both_iff v).mp hp).1.symm.trans ((T.neither_iff v).mp hm).1

theorem ProjectionPair.difference :
    LinearMap.ker (T.P - T.Q).mulVecLin = T.both ⊔ T.neither := by
  ext v
  rw [LinearMap.mem_ker,mulVecLin_apply,sub_mulVec,sub_eq_zero,Submodule.mem_sup]
  constructor
  · intro hv
    have hp : T.P *ᵥ T.P *ᵥ v = T.P *ᵥ v := by rw [mulVec_mulVec,T.sqP]
    have hq : T.Q *ᵥ T.P *ᵥ v = T.Q *ᵥ v := by rw [hv,mulVec_mulVec,T.sqQ]
    exact ⟨T.P *ᵥ v,(T.both_iff _).mpr ⟨hp,hq.trans hv.symm⟩,v - T.P *ᵥ v,
      (T.neither_iff _).mpr ⟨by rw [mulVec_sub,hp,sub_self],by rw [mulVec_sub,hq,sub_self]⟩,
      add_sub_cancel _ _⟩
  rintro ⟨x,hx,y,hy,rfl⟩
  obtain ⟨h1,h2⟩ := (T.both_iff _).mp hx
  obtain ⟨h3,h4⟩ := (T.neither_iff _).mp hy
  rw [mulVec_add,mulVec_add,h1,h2,h3,h4]

theorem ProjectionPair.nullity :
    finrank ℂ (LinearMap.ker (T.P - T.Q).mulVecLin) =
      finrank ℂ T.both + finrank ℂ T.neither := by
  rw [T.difference,← Submodule.finrank_sup_add_finrank_inf_eq,T.disjoint.eq_bot,
    finrank_bot,add_zero]

theorem ProjectionPair.low :
    LinearMap.ker (T.P + T.Q).mulVecLin = T.neither :=
  sum_of_projections_ker T.starP T.starQ T.sqP T.sqQ

variable [DecidableEq I]

theorem ProjectionPair.high :
    LinearMap.ker ((1-T.P) + (1-T.Q)).mulVecLin = T.both := by
  have hs {P : CBlock I} (h : P * P = P) : (1-P) * (1-P) = 1-P := by
    rw [sub_mul,one_mul,mul_sub,mul_one,h,sub_self,sub_zero]
  rw [sum_of_projections_ker (by rw [conjTranspose_sub,conjTranspose_one,T.starP])
    (by rw [conjTranspose_sub,conjTranspose_one,T.starQ]) (hs T.sqP) (hs T.sqQ)]
  ext v
  simp only [Submodule.mem_inf,LinearMap.mem_ker,mulVecLin_apply,sub_mulVec,one_mulVec,
    sub_eq_zero,T.both_iff]
  exact and_congr eq_comm eq_comm

theorem ProjectionPair.index :
    (T.P + T.Q - 1).trace = (finrank ℂ T.both : ℂ) - finrank ℂ T.neither := by
  have hs := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range T.P.mulVecLin) (LinearMap.range T.Q.mulVecLin)
  have hn := stackedMaps_count T.starP T.starQ
  rw [trace_sub,trace_add,trace_one,projection_trace_card T.sqP,projection_trace_card T.sqQ,
    ← Nat.cast_add,← hs,← hn,Nat.cast_add,Nat.cast_add,ProjectionPair.both,ProjectionPair.neither]
  abel

end XuGap

#print axioms XuGap.projection_range_iff
#print axioms XuGap.ProjectionPair.both_iff
#print axioms XuGap.ProjectionPair.neither_iff
#print axioms XuGap.ProjectionPair.disjoint
#print axioms XuGap.ProjectionPair.difference
#print axioms XuGap.ProjectionPair.nullity
#print axioms XuGap.ProjectionPair.low
#print axioms XuGap.ProjectionPair.high
#print axioms XuGap.ProjectionPair.index
