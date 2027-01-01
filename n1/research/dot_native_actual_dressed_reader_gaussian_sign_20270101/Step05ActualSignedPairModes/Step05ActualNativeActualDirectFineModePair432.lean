import Step05ActualNativeSignedJModeGram432

/-! Actual signed physical native fine pair on two genuine finite
Fourier modes. Every positive face, both J roles, all three colors
and the same full signed channel roster are retained. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualSixPhysicalRows851
open scoped Matrix BigOperators
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩

def rawTopNativeDoubledFaceEquiv432:HistTwo×Fin 2≃HistDoubledTwo where
  toFun r:=registeredDoubledFace r.1 r.2
  invFun :=fun
    | .inl q=>(q,0)
    | .inr q=>(q,1)
  left_inv:=by intro r;rcases r with ⟨q,t⟩;fin_cases t <;> simp [registeredDoubledFace]
  right_inv:=by intro r;cases r <;> simp [registeredDoubledFace]

theorem rawTopNativeMatrixInnerGram432{I K:Type}[Fintype I][Fintype K]
    (P:Matrix K I ℂ)(u v:I→ℂ):
    (∑r:K,star ((P*ᵥu) r)*(P*ᵥv) r)=
      ∑i:I,star (u i)*((Pᴴ*P)*ᵥv) i:=by
  change star (P*ᵥu)⬝ᵥ(P*ᵥv)=star u⬝ᵥ((Pᴴ*P)*ᵥv)
  simp only [←Matrix.mulVec_mulVec,Matrix.star_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul]

theorem rawTopNativeSignedDFTInner432(cut center:RawTopOrdinaryCoordinate432 N)(h:RawTopOrdinarySignedChannel432)
    (a b:HistAlias N.val):
    (∑x:Site N.val,star (actualOldNativeDFT432 N a (rawTopOrdinarySignedNativeSite432 N cut center h x))*
      actualOldNativeDFT432 N b (rawTopOrdinarySignedNativeSite432 N cut center h x))=
      if a=b then (N.val:ℂ)^4 else 0:=by
  calc
    _=∑x:Site N.val,star (actualOldNativeDFT432 N a x)*actualOldNativeDFT432 N b x:=
      (rawTopNativeSignedSiteEquiv432 cut center h).sum_comp _
    _=_:=actualOldNativeDFTInner432 N a b

theorem rawTopNativePhysicalPairFactored432{X K:Type}[Fintype X][Fintype K]
    (f g:X→ℂ)(u v:K→ℂ):
    (∑x:X,∑r:K,star (f x*u r)*(g x*v r))=
      (∑x:X,star (f x)*g x)*(∑r:K,star (u r)*v r):=by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [star_mul]
  ring

def rawTopNativeFinePairComplex432(steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (cut center:RawTopOrdinaryCoordinate432 N)(A B:Link N.val→Fin 3→ℂ):ℂ:=
  ((Fintype.card RawTopOrdinarySignedChannel432:ℂ)⁻¹)*
  ∑h:RawTopOrdinarySignedChannel432,∑x:Site N.val,∑r:Fin 3×HistTwo×Fin 2,
    star (rawTopNativeSignedJPhysicalRow432 steps row cut center h A (x,r.2.1,r.1) r.2.2)*
      rawTopNativeSignedJPhysicalRow432 steps row cut center h B (x,r.2.1,r.1) r.2.2

theorem rawTopNativeFinePairComplexOnModes432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (cut center:RawTopOrdinaryCoordinate432 N)(a b:HistAlias N.val)(u v:Fin 4→Fin 3→ℂ):
    let p:HistMomentum:=fun i=>(actualPhysicalMeshMomentum432 N (actualPhysicalCenteredMeshIndex432 N a) i:ℂ)
    rawTopNativeFinePairComplex432 steps row cut center
      (fun e c=>actualOldNativeDFT432 N a e.1*u e.2 c)
      (fun e c=>actualOldNativeDFT432 N b e.1*v e.2 c)=
    if a=b then (N.val:ℂ)^4*∑c:Fin 3,∑i:Fin 4,
      star (u i c)*(actualHistCurvatureK432 (actualOldDiagonalHistory432 steps) p*ᵥ(fun j=>v j c)) i
    else 0:=by
  intro p
  let m:=actualPhysicalCenteredMeshIndex432 N a
  let n:=actualPhysicalCenteredMeshIndex432 N b
  let q:HistMomentum:=fun i=>(actualPhysicalMeshMomentum432 N n i:ℂ)
  let S:=actualOldDiagonalHistory432 steps
  let P:=fun h:RawTopOrdinarySignedChannel432=>
    let σ:=rawTopNativeSignedCochain432 h
    let k:=histSignedMomentum σ p
    actualJSymbol S row.σfine row.cdfine row.fineRoot k*histD1 k*actualOldC1Signed432 σ p
  let R:=fun h:RawTopOrdinarySignedChannel432=>
    let σ:=rawTopNativeSignedCochain432 h
    let k:=histSignedMomentum σ q
    actualJSymbol S row.σfine row.cdfine row.fineRoot k*histD1 k*actualOldC1Signed432 σ q
  let U:=fun h (r:Fin 3×HistTwo×Fin 2)=>(P h*ᵥ(fun j=>u j r.1)) (registeredDoubledFace r.2.1 r.2.2)
  let V:=fun h (r:Fin 3×HistTwo×Fin 2)=>(R h*ᵥ(fun j=>v j r.1)) (registeredDoubledFace r.2.1 r.2.2)
  have ha:=actualPhysicalCenteredMeshInBox432 N a
  have hb:=actualPhysicalCenteredMeshInBox432 N b
  have hRowA(h:RawTopOrdinarySignedChannel432)(x:Site N.val)(r:Fin 3×HistTwo×Fin 2):
    rawTopNativeSignedJPhysicalRow432 steps row cut center h
      (fun e c=>actualOldNativeDFT432 N a e.1*u e.2 c) (x,r.2.1,r.1) r.2.2=
      actualOldNativeDFT432 N a (rawTopOrdinarySignedNativeSite432 N cut center h x)*U h r:=
    rawTopNativeSignedJPhysicalMode432 J steps hA hJ κmin hmin hκ row hRow cut center h m ha u _ _
  have hRowB(h:RawTopOrdinarySignedChannel432)(x:Site N.val)(r:Fin 3×HistTwo×Fin 2):
    rawTopNativeSignedJPhysicalRow432 steps row cut center h
      (fun e c=>actualOldNativeDFT432 N b e.1*v e.2 c) (x,r.2.1,r.1) r.2.2=
      actualOldNativeDFT432 N b (rawTopOrdinarySignedNativeSite432 N cut center h x)*V h r:=
    rawTopNativeSignedJPhysicalMode432 J steps hA hJ κmin hmin hκ row hRow cut center h n hb v _ _
  unfold rawTopNativeFinePairComplex432
  simp_rw [hRowA,hRowB,rawTopNativePhysicalPairFactored432,rawTopNativeSignedDFTInner432]
  by_cases he:a=b
  · subst b
    simp only [if_pos rfl]
    have hMode(h:RawTopOrdinarySignedChannel432):
      (∑r:Fin 3×HistTwo×Fin 2,star (U h r)*V h r)=
        ∑c:Fin 3,∑i:Fin 4,star (u i c)*(actualHistCurvatureK432 S p*ᵥ(fun j=>v j c)) i:=by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro c _
      change (∑r:HistTwo×Fin 2,star ((P h*ᵥ(fun j=>u j c)) (registeredDoubledFace r.1 r.2))*
        (P h*ᵥ(fun j=>v j c)) (registeredDoubledFace r.1 r.2))=_
      rw [show (∑r:HistTwo×Fin 2,star ((P h*ᵥ(fun j=>u j c)) (registeredDoubledFace r.1 r.2))*
        (P h*ᵥ(fun j=>v j c)) (registeredDoubledFace r.1 r.2))=
        ∑r:HistDoubledTwo,star ((P h*ᵥ(fun j=>u j c)) r)*(P h*ᵥ(fun j=>v j c)) r
        from rawTopNativeDoubledFaceEquiv432.sum_comp
          (fun r:HistDoubledTwo=>star ((P h*ᵥ(fun j=>u j c)) r)*(P h*ᵥ(fun j=>v j c)) r)]
      rw [rawTopNativeMatrixInnerGram432,
        show (P h)ᴴ*P h=actualHistCurvatureK432 S p from
          rawTopNativeSignedJModeGram432 J steps hA hJ κmin hmin hκ row hRow h m ha]
    simp_rw [hMode,Finset.sum_const,nsmul_eq_mul]
    letI : Nonempty RawTopOrdinarySignedChannel432:=⟨(Equiv.refl _,fun _=>true)⟩
    have hcard:(Fintype.card RawTopOrdinarySignedChannel432:ℂ)≠0:=by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card RawTopOrdinarySignedChannel432≠0)
    field_simp [hcard]
    try simp only [if_true,Finset.card_univ]
    try rw [show S=actualOldDiagonalHistory432 steps from rfl]
    ring
  · simp [he]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeFinePairComplexOnModes432
