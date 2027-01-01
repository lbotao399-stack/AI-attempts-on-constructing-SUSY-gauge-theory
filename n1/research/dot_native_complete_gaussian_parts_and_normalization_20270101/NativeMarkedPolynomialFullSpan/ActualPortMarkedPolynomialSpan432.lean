import ActualPortMarkedPolynomialCAR432
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
/-! Extend the exact undivided native marked equality from arbitrary
ordered complex words to the full exterior polynomial algebra.
The representation is genuinely algebraic and the same field-independent
reference appears; ordinary coefficients are conjugated on the CAR side. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
open scoped InnerProductSpace
noncomputable section
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
set_option maxHeartbeats 900000

def actualPortSigmaLinearEmb432:(n→ℂ)→ₗ[ℂ]((n⊕n)→ℂ) where
  toFun x:=Sum.elim x 0
  map_add' x y:=by funext i;cases i <;> simp
  map_smul' c x:=by funext i;cases i <;> simp

theorem actualPortSigmaEmbIota432(v:n→ℂ):
    ExteriorAlgebra.map (actualPortSigmaLinearEmb432 (n:=n)) (ExteriorAlgebra.ι ℂ v)=
      actualPortSigmaLinear432 v:=by
  rw [ExteriorAlgebra.map_apply_ι]
  have h:actualPortSigmaLinearEmb432 v=∑i,v i•(Pi.single (Sum.inl i:n⊕n) 1:((n⊕n)→ℂ)):=by
    funext j
    rcases j with j|j <;> simp [actualPortSigmaLinearEmb432,Pi.single_apply,Finset.sum_ite_eq']
  rw [h,map_sum]
  simp only [map_smul,actualPortSigmaLinear432,actualPortGrassGen432]
  first
  | rfl
  | apply sum_congr rfl
    intro i hi
    apply congrArg (fun z:actualPortGrass432 (n⊕n)=>v i•z)
    apply congrArg (fun z:(n⊕n)→ℂ=>ExteriorAlgebra.ι ℂ z)
    funext j
    by_cases h:j=(Sum.inl i:n⊕n) <;> simp [Pi.single_apply,h]

theorem actualPortSigmaEmbWord432(vs:List (n→ℂ)):
    ExteriorAlgebra.map (actualPortSigmaLinearEmb432 (n:=n))
      (vs.map (ExteriorAlgebra.ι ℂ)).prod=actualPortSigmaLinearWord432 vs:=by
  induction vs with
  | nil=>simp [actualPortSigmaLinearWord432]
  | cons v vs ih=>
    rw [List.map_cons,List.prod_cons,map_mul,actualPortSigmaEmbIota432,ih] <;> rfl

theorem actualPortNativeReaderAlgAntiWord432(s:Finset n)(J:Op n)(hSupport:∀i r,r∉s→J i r=0)
    (hJ:cc J=J)(vs:List (n→ℂ)):
    cc (actualPortNativeReaderAlg432 s J hSupport (vs.map (ExteriorAlgebra.ι ℂ)).prod)=
      actualPortNativeReaderAntiWord432 s J vs:=by
  induction vs with
  | nil=>simp [actualPortNativeReaderAntiWord432]
  | cons v vs ih=>
    rw [List.map_cons,List.prod_cons,map_mul,cc_mul,actualPortNativeReaderAlgAntiIota432 s J hSupport hJ v,ih] <;> rfl

theorem actualPortMarkedPolynomialSpan432(s:Finset n)(C P:Op n)(r:ℕ)
    (hC:Cᵀ= -C)(hCr:cc C=C)(hU:C*star C=1)(hB:Commute (cutM sᶜ) C)
    (hP:IsStarProjection P)(hPC:P*C=C*cc P)(hr:P.trace=(r:ℂ))(hcap:r≤Fintype.card n)
    (href:‖pf C sᶜ‖=1)(hSupport:∀i j,j∉s→(C*cutM s) i j=0)
    (O:actualPortGrass432 n):
    actualPortMarkedNativeFiberPoly432 s C P
      (ExteriorAlgebra.map (actualPortSigmaLinearEmb432 (n:=n)) O)=
      actualPortMarkedNativeFiber432 s C (cutM sᶜ) []*star (inner ℂ (filled (cutM sᶜ) C)
        (acts (cc (actualPortNativeReaderAlg432 s (C*cutM s) hSupport O)) (filled P C))):=by
  have hJ:cc (C*cutM s)=C*cutM s:=by rw [cc_mul,hCr,cut_real]
  have hmem:O∈Submodule.span ℂ (Set.range fun x:Σk:ℕ,Fin k→(n→ℂ)=>ExteriorAlgebra.ιMulti ℂ x.1 x.2):=by
    rw [ExteriorAlgebra.ιMulti_span]
    trivial
  induction hmem using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨k,v⟩,rfl⟩:=hx
    dsimp only
    rw [ExteriorAlgebra.ιMulti_apply]
    have hword:(List.ofFn (fun i=>ExteriorAlgebra.ι ℂ (v i)))=
      (List.ofFn v).map (ExteriorAlgebra.ι ℂ):=by rw [List.map_ofFn] <;> rfl
    rw [hword,actualPortSigmaEmbWord432,actualPortNativeReaderAlgAntiWord432 s (C*cutM s) hSupport hJ]
    simpa [actualPortGrassWord432,actualPortNativeFourierWord432] using
      actualPortMarkedComplexWords432 s C P r hC hCr hU hB hP hPC hr hcap href [] (List.ofFn v)
  | zero =>simp [actualPortMarkedNativeFiberPoly432,cc_zero]
  | add x y hx hy ihx ihy =>
    simp only [map_add,actualPortMarkedNativeFiberPoly432,mul_add,cc_add,ContinuousLinearMap.add_apply,inner_add_right,star_add] at ihx ihy ⊢
    rw [ihx,ihy] <;> rfl
  | smul c x hx ih =>
    simp only [map_smul,actualPortMarkedNativeFiberPoly432,mul_smul_comm,cc_smul,ContinuousLinearMap.smul_apply,inner_smul_right,star_mul',star_star] at ih ⊢
    rw [ih]
    simp [smul_eq_mul] <;> ring
end
end Paper
#print axioms Paper.actualPortSigmaEmbIota432
#print axioms Paper.actualPortSigmaEmbWord432
#print axioms Paper.actualPortNativeReaderAlgAntiWord432
#print axioms Paper.actualPortMarkedPolynomialSpan432
