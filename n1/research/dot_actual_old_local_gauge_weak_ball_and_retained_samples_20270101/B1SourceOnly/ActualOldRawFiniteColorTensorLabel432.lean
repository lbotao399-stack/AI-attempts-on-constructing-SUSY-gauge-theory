import LatticeGap.Fields
import ActualOldOrderedTensorWordNative432

/-! Literal actual Raw representative fixed derivative/spin
letter shape, with complete simultaneous colour coefficients.
Finite sums of these are precisely the expanded symmetrized
jet tensors. No quotient-level replacement of gauge invariance. -/
noncomputable section
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01
namespace WeightTurn
open LatticeGap
variable {n:ℕ}

def actualOldRawColorWord432(f:Fin n→Letter)(c:Fin n→Fin 3):Raw:=
  word (List.ofFn fun i=>(f i,c i))

theorem actualOldRawColorWord_ordered432(f:Fin n→Letter)(c:Fin n→Fin 3):
    actualOldRawColorWord432 f c=
      actualOldOrderedTensorWord432 (fun i=>FreeAlgebra.ι ℂ (f i,c i)):=by
  unfold actualOldRawColorWord432 word actualOldOrderedTensorWord432
  rw [List.map_ofFn]

def actualOldRawColorTensor432(f:Fin n→Letter)(a:(Fin n→Fin 3)→ℂ):Raw:=
  ∑c,a c • actualOldRawColorWord432 f c

theorem actualOldRawColorWord_turn432(f:Fin n→Letter)(c:Fin n→Fin 3)(u:SU2):
    turn u (actualOldRawColorWord432 f c)=
      ∑d:Fin n→Fin 3,(∏i,(adjColor u (c i) (d i):ℂ)) • actualOldRawColorWord432 f d:=by
  simp only [actualOldRawColorWord_ordered432,actualOldOrderedTensorWord432,map_list_prod,List.map_ofFn]
  have h:=actualOldOrderedTensorWord_expand432 (A:=Raw) n
    (fun i d=>FreeAlgebra.ι ℂ (f i,d)) (fun i d=>(adjColor u (c i) d:ℂ))
  simpa [actualOldOrderedTensorWord432,turn] using h

theorem actualOldRawColorTensor_invariant432(f:Fin n→Letter)(a:(Fin n→Fin 3)→ℂ)
    (ha:∀u:SU2,∀d:Fin n→Fin 3,
      (∑c,a c*(∏i,(adjColor u (c i) (d i):ℂ)))=a d):
    ∀u:SU2,turn u (actualOldRawColorTensor432 f a)=actualOldRawColorTensor432 f a:=by
  intro u
  unfold actualOldRawColorTensor432
  simp only [map_sum,map_smul,actualOldRawColorWord_turn432,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  rw [←Finset.sum_smul,ha]

theorem actualOldRawColorTensor_dim432(f:Fin n→Letter)(a:(Fin n→Fin 3)→ℂ)
    (hn:0<n)(k:ℕ)
    (hd:∀c:Fin n→Fin 3,wordWeight (List.ofFn fun i=>(f i,c i))≤k):
    actualOldRawColorTensor432 f a∈rawDim k:=by
  unfold actualOldRawColorTensor432
  apply Submodule.sum_mem
  intro c hc
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨List.ofFn (fun i=>(f i,c i)),?_,hd c,rfl⟩
  intro h
  have hh:=congrArg List.length h
  simp at hh
  omega

theorem actualOldRawColorTensor_polyDim432(f:Fin n→Letter)(a:(Fin n→Fin 3)→ℂ)
    (hn:0<n)(k:ℕ)
    (hd:∀c:Fin n→Fin 3,wordWeight (List.ofFn fun i=>(f i,c i))≤k)
    (ha:∀u:SU2,∀d:Fin n→Fin 3,
      (∑c,a c*(∏i,(adjColor u (c i) (d i):ℂ)))=a d):
    actualOldRawColorTensor432 f a∈polyDim k:=
  ⟨actualOldRawColorTensor_dim432 f a hn k hd,
    actualOldRawColorTensor_invariant432 f a ha⟩

/-- Literal actual Label from original Raw, not an abstract
tensor quotient. This uses the existing target classicalZero. -/
def actualOldRawColorTensorLabel432(f:Fin n→Letter)(a:(Fin n→Fin 3)→ℂ)
    (hn:0<n)(k:ℕ)
    (hd:∀c:Fin n→Fin 3,wordWeight (List.ofFn fun i=>(f i,c i))≤k)
    (ha:∀u:SU2,∀d:Fin n→Fin 3,
      (∑c,a c*(∏i,(adjColor u (c i) (d i):ℂ)))=a d):Label:=
  ⟨classicalZero.mkQ (actualOldRawColorTensor432 f a),
    (le_iSup (fun k=>labelsUpTo k) k)
      (Submodule.mem_map.mpr ⟨actualOldRawColorTensor432 f a,
        actualOldRawColorTensor_polyDim432 f a hn k hd ha,rfl⟩)⟩

theorem actualOldRawColorTensorLabel_dim432(f:Fin n→Letter)(a:(Fin n→Fin 3)→ℂ)
    (hn:0<n)(k:ℕ)
    (hd:∀c:Fin n→Fin 3,wordWeight (List.ofFn fun i=>(f i,c i))≤k)
    (ha:∀u:SU2,∀d:Fin n→Fin 3,
      (∑c,a c*(∏i,(adjColor u (c i) (d i):ℂ)))=a d):
    actualOldRawColorTensorLabel432 f a hn k hd ha∈Label.dim k:=by
  change classicalZero.mkQ (actualOldRawColorTensor432 f a)∈labelsUpTo k
  exact Submodule.mem_map.mpr ⟨actualOldRawColorTensor432 f a,
    actualOldRawColorTensor_polyDim432 f a hn k hd ha,rfl⟩

/-- Exact finite sum over all actual type/coordinate/derivative
shape indices, allowing different numbers of true factors.
The genuine invariant coefficient of each expanded shape is
supplied by the colour-blind coordinate construction. -/
variable {I:Type*}[Fintype I]
def actualOldRawFiniteColorTensor432
    (m:I→ℕ)(f:∀i,Fin (m i)→Letter)(a:∀i,(Fin (m i)→Fin 3)→ℂ):Raw:=
  ∑i,actualOldRawColorTensor432 (f i) (a i)

theorem actualOldRawFiniteColorTensor_polyDim432
    (m:I→ℕ)(f:∀i,Fin (m i)→Letter)(a:∀i,(Fin (m i)→Fin 3)→ℂ)(k:ℕ)
    (hm:∀i,0<m i)
    (hd:∀i,∀c:Fin (m i)→Fin 3,wordWeight (List.ofFn fun j=>(f i j,c j))≤k)
    (ha:∀i,∀u:SU2,∀d:Fin (m i)→Fin 3,
      (∑c,a i c*(∏j,(adjColor u (c j) (d j):ℂ)))=a i d):
    actualOldRawFiniteColorTensor432 m f a∈polyDim k:=by
  unfold actualOldRawFiniteColorTensor432
  exact Submodule.sum_mem _ (fun i hi=>actualOldRawColorTensor_polyDim432 _ _ (hm i) k (hd i) (ha i))

def actualOldRawFiniteColorTensorLabel432
    (m:I→ℕ)(f:∀i,Fin (m i)→Letter)(a:∀i,(Fin (m i)→Fin 3)→ℂ)(k:ℕ)
    (hm:∀i,0<m i)
    (hd:∀i,∀c:Fin (m i)→Fin 3,wordWeight (List.ofFn fun j=>(f i j,c j))≤k)
    (ha:∀i,∀u:SU2,∀d:Fin (m i)→Fin 3,
      (∑c,a i c*(∏j,(adjColor u (c j) (d j):ℂ)))=a i d):Label:=
  ⟨classicalZero.mkQ (actualOldRawFiniteColorTensor432 m f a),
    (le_iSup (fun k=>labelsUpTo k) k)
      (Submodule.mem_map.mpr ⟨actualOldRawFiniteColorTensor432 m f a,
        actualOldRawFiniteColorTensor_polyDim432 m f a k hm hd ha,rfl⟩)⟩

theorem actualOldRawFiniteColorTensorLabel_dim432
    (m:I→ℕ)(f:∀i,Fin (m i)→Letter)(a:∀i,(Fin (m i)→Fin 3)→ℂ)(k:ℕ)
    (hm:∀i,0<m i)
    (hd:∀i,∀c:Fin (m i)→Fin 3,wordWeight (List.ofFn fun j=>(f i j,c j))≤k)
    (ha:∀i,∀u:SU2,∀d:Fin (m i)→Fin 3,
      (∑c,a i c*(∏j,(adjColor u (c j) (d j):ℂ)))=a i d):
    actualOldRawFiniteColorTensorLabel432 m f a k hm hd ha∈Label.dim k:=by
  change classicalZero.mkQ (actualOldRawFiniteColorTensor432 m f a)∈labelsUpTo k
  exact Submodule.mem_map.mpr ⟨actualOldRawFiniteColorTensor432 m f a,
    actualOldRawFiniteColorTensor_polyDim432 m f a k hm hd ha,rfl⟩

end WeightTurn
