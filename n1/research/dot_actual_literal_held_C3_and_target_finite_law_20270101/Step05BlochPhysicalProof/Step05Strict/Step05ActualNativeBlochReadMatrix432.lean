import Mathlib.Analysis.Matrix.PosDef
import Step05ActualNativeBlochUnitKernel432
import Step05ActualNativeCompactBlochFloor432
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Exact finite cell reference read: physical curl, centered noise,
and adjoint of the very same Bloch gauge map. It uses the
actual ordered draw offset roster, not a free frame matrix. -/
namespace Step17Source.Occupied.Marked
noncomputable section
open Matrix
open scoped BigOperators Matrix ComplexOrder
abbrev RawTopBlochSlot432(L:ℕ) : Type :=(RawTopBlochCell432 L×Fin 4)⊕Unit
abbrev RawTopBlochPhysicalRow432(L:ℕ) : Type :=(RawTopBlochCell432 L×Fin 4×Fin 4)⊕Fin 4
abbrev RawTopBlochAllRow432(L:ℕ) : Type :=RawTopBlochPhysicalRow432 L⊕RawTopBlochCell432 L

def rawTopBlochJointOfVector432(L:ℕ)(v:RawTopBlochSlot432 L→ℂ):RawTopBlochJoint432 L:=
  (fun r j=>v (.inl (r,j)),v (.inr ()))

def rawTopBlochVectorOfJoint432(L:ℕ)(p:RawTopBlochJoint432 L):RawTopBlochSlot432 L→ℂ:=
  fun i=>match i with
  | .inl (r,j)=>p.1 r j
  | .inr _=>p.2

theorem rawTopBlochVectorJointInv432(L:ℕ)(v:RawTopBlochSlot432 L→ℂ):
    rawTopBlochVectorOfJoint432 L (rawTopBlochJointOfVector432 L v)=v:=by
  funext i
  cases i with
  | inl p=>rcases p with ⟨r,j⟩;rfl
  | inr p=>cases p;rfl

def rawTopBlochGaugeRead432 {D:Type}[Fintype D](L:ℕ)(hL:0<L)(u:Fin 4→ℂ)(offset:D→RawTopBlochCoord432)
    (i:RawTopBlochSlot432 L):((RawTopBlochCell432 L→ℂ)→ₗ[ℂ]ℂ) where
  toFun q:=rawTopBlochVectorOfJoint432 L (rawTopBlochGaugeData432 L hL u offset q) i
  map_add' q t:=by
    cases i with
    | inl r=>
      rcases r with ⟨r,j⟩
      simp [rawTopBlochVectorOfJoint432,rawTopBlochGaugeData432,rawTopBlochExtend432,mul_add]
      ring
    | inr _=>
      simp [rawTopBlochVectorOfJoint432,rawTopBlochGaugeData432,rawTopBlochSampleMean432,rawTopBlochExtend432,
        mul_add,Finset.sum_add_distrib]
      ring
  map_smul' z q:=by
    cases i with
    | inl r=>
      rcases r with ⟨r,j⟩
      simp [rawTopBlochVectorOfJoint432,rawTopBlochGaugeData432,rawTopBlochExtend432,smul_eq_mul]
      ring
    | inr _=>
      simp [rawTopBlochVectorOfJoint432,rawTopBlochGaugeData432,rawTopBlochSampleMean432,rawTopBlochExtend432,
        smul_eq_mul,mul_left_comm _ z _,←Finset.mul_sum]
      ring

def rawTopBlochGaugeMatrix432 {D:Type}[Fintype D](L:ℕ)(hL:0<L)(u:Fin 4→ℂ)(offset:D→RawTopBlochCoord432):
    Matrix (RawTopBlochSlot432 L) (RawTopBlochCell432 L) ℂ:=
  fun i r=>rawTopBlochGaugeRead432 L hL u offset i (Pi.single r 1)

theorem rawTopBlochMatrixLinearRead432 {ι κ:Type}[Fintype ι][DecidableEq ι](f:κ→(ι→ℂ)→ₗ[ℂ]ℂ)
    (v:ι→ℂ)(i:κ):
    (((fun (i:κ) (j:ι)=>f i (Pi.single j 1)):Matrix κ ι ℂ)*ᵥv) i = f i v:=by
  classical
  have h:(∑j:ι,v j • Pi.single j 1)=v:=by
    funext k
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,Finset.sum_ite_eq',Finset.sum_ite_eq,eq_comm]
  change (∑j:ι,f i (Pi.single j 1)*v j)=f i v
  calc
    _=f i (∑j:ι,v j • Pi.single j 1):=by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul,smul_eq_mul,mul_comm]
    _=f i v:=congrArg (f i) h

theorem rawTopBlochGaugeMatrixRead432 {D:Type}[Fintype D](L:ℕ)(hL:0<L)(u:Fin 4→ℂ)(offset:D→RawTopBlochCoord432)
    (q:RawTopBlochCell432 L→ℂ):
    rawTopBlochGaugeMatrix432 L hL u offset*ᵥq=rawTopBlochVectorOfJoint432 L (rawTopBlochGaugeData432 L hL u offset q):=by
  funext i
  exact rawTopBlochMatrixLinearRead432 (rawTopBlochGaugeRead432 L hL u offset) q i

theorem rawTopBlochPhysicalGaugeKernel432 {D:Type}[Fintype D][Nonempty D](L:ℕ)(hL:0<L)
    (u:Fin 4→Circle)(offset:D→RawTopBlochCoord432)(v:RawTopBlochSlot432 L→ℂ)
    (hc:∀r i j,rawTopBlochCurlData432 L hL (fun k=>(u k:ℂ)) (rawTopBlochJointOfVector432 L v).1 r i j=0)
    (hn:∀j,rawTopBlochNoiseData432 L hL (fun k=>(u k:ℂ)) offset (rawTopBlochJointOfVector432 L v) j=0)
    (hg:(rawTopBlochGaugeMatrix432 L hL (fun k=>(u k:ℂ)) offset)ᴴ*ᵥv=0):
    v=0:=by
  let U:=fun i:Fin 4=>(u i:ℂ)
  let p:=rawTopBlochJointOfVector432 L v
  have hU:∀i,U i≠0:=fun i=>(u i).coe_ne_zero
  have hKer:∃q:RawTopBlochCell432 L→ℂ,rawTopBlochGaugeData432 L hL U offset q=p:=by
    by_cases h:∃i,U i≠1
    · exact rawTopBlochKernelDataNontrivial432 L hL U hU offset p h hc hn
    · have hunit:U=rawTopBlochUnitPhase432:=by
        funext i
        exact Classical.not_not.mp (fun hi=>h ⟨i,hi⟩)
      haveI:NeZero L:=⟨hL.ne'⟩
      change ∃q,rawTopBlochGaugeData432 L hL U offset q=p
      rw [hunit]
      apply rawTopBlochUnitKernelData432 L hL offset p
      · change ∀r i j,rawTopBlochCurlData432 L hL U p.1 r i j=0 at hc
        rw [hunit] at hc
        exact hc
      · change ∀j,rawTopBlochNoiseData432 L hL U offset p j=0 at hn
        rw [hunit] at hn
        exact hn
  obtain ⟨q,hq⟩:=hKer
  let R:=rawTopBlochGaugeMatrix432 L hL U offset
  have he:R*ᵥq=v:=by
    rw [rawTopBlochGaugeMatrixRead432,hq]
    exact rawTopBlochVectorJointInv432 L v
  have hz:star v⬝ᵥv=0:=by
    rw [←he,Matrix.star_mulVec,←Matrix.dotProduct_mulVec]
    change star q⬝ᵥ(Rᴴ*ᵥ(R*ᵥq))=0
    rw [he,hg,dotProduct_zero]
  exact dotProduct_star_self_eq_zero.mp hz

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopBlochPhysicalGaugeKernel432
