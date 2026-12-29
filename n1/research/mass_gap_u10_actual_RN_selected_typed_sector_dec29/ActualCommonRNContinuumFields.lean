import XuGap.ActualCommonRNFieldRegister
import XuGap.ActualCommonRNLocalityClosure
import XuGap.ActualCommonRNSuperalgebra
import XuGap.ContinuumDomain
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (R:UnitResolution H)

/-- Literal original point-corner register: actual origin and same U(x)
transport gives B, original energy bound and scalar strong continuity. -/
structure ActualRNPointRegister (R:UnitResolution H) where
  B:Momentum→ℕ→ℕ→H→L[ℂ]H
  m:ℕ
  C:ℝ
  nonneg:0≤C
  growth:∀ x (j k:ℕ),‖B x j k‖≤C*(1+(j:ℝ)+k)^m
  cont:∀ j k (u v:H),Continuous fun x=>⟪u,B x j k v⟫_ℂ

variable {R}
def ActualRNPointRegister.form (P:ActualRNPointRegister R):PointForm R.pieces:=
  actualRNPointForm R.pieces P.m P.C P.nonneg P.B P.growth P.cont

def actualRNFieldParityScalar (b:Bool):ℂ:=if b then -1 else 1

/-- Original compact-word physical field metadata and literal same-fiber
finite-band receivers. No independent fully typed ContinuumFields is
an input; every act/back/read is built from the actual registered rows. -/
structure ActualRNContinuumRegister (ι:Type) where
  parity:ι→Bool
  conjugate:ι→ι
  involutive:Function.Involutive conjugate
  same:∀ i,parity (conjugate i)=parity i
  point:ι→ActualRNPointRegister R
  forward:ι→SpaceTest→ActualRNFullFieldRegister R
  back:ι→SpaceTest→ActualRNFullFieldRegister R
  dagger:∀ i f j k (v u:H),⟪(forward i f).cols j (R.band j v),R.band k u⟫_ℂ=
    ⟪R.band j v,(back i f).cols k (R.band k u)⟫_ℂ
  pointAdj:∀ i x j k (u v:R.smooth),⟪R.band j u,(point (conjugate i)).B x j k (R.band k v)⟫_ℂ=
    conj ⟪R.band k v,(point i).B x k j (R.band j u)⟫_ℂ
  sample:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→∀ j k (u v:R.smooth),
    ⟪R.band j u,(forward i f).cols k (R.band k v)⟫_ℂ=∫ x,f x*⟪R.band j u,(point i).B x j k (R.band k v)⟫_ℂ
  localBand:∀ i j (f g:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→HasCompactSupport (⇑g:Momentum→ℂ)→
    apart (tsupport f) (tsupport g)→∀ k:ℕ,∀ v:H,
    ((forward i f).act*(forward j g).act-actualRNFieldParityScalar (parity i && parity j)•((forward j g).act*(forward i f).act))
    (⟨R.band k v,R.band_smooth k v⟩:R.smooth)=0

variable (F:ActualRNContinuumRegister (R:=R) ι)
  (P:Fin 4→ActualRNDiagonalRegister R) (Q B:Fin 2→ActualRNDiagonalRegister R)
  (hS:ActualRNChargeBandLaws P Q B)
  (T:H→L[ℂ]H) (hInv:∀ v,T (T v)=v) (hAdj:ContinuousLinearMap.adjoint T=T)
  (hComm:∀ k,Commute T (R.band k))
  (Ω:R.smooth) (hΩ:‖(Ω:H)‖=1) (hEven:T Ω=Ω)
  (hQ:∀ i k,(Q i).col k*T=(-1:ℂ)•(T*(Q i).col k))
  (hBar:∀ i k,(B i).col k*T=(-1:ℂ)•(T*(B i).col k))
  (hHom:∀ i f k,(F.forward i f).cols k*T=actualRNFieldParityScalar (F.parity i)•(T*(F.forward i f).cols k))

/-- The actual same-fiber field object is now built in Lean from literal
finite-band originals and one common spectral domain. -/
def actualRNContinuumFields : ContinuumFields R ι where
  susy:=actualRNAssembledSuperalgebra hS
  grade:=actualRNGrading R T hInv hAdj hComm
  vacuum:=Ω
  normalized:=hΩ
  evenVacuum:=hEven
  oddQ i:=by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change actualRNFieldTotal R (Q i).col ⟨T v,actualRNGrade_preserves R T hComm v⟩=-T (actualRNFieldTotal R (Q i).col v)
    simpa using actualRNFieldTotal_homogeneous R T hComm (Q i).col (Q i).m (Q i).K (Q i).nonneg (Q i).bound (-1) (hQ i) v
  oddBar i:=by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change actualRNFieldTotal R (B i).col ⟨T v,actualRNGrade_preserves R T hComm v⟩=-T (actualRNFieldTotal R (B i).col v)
    simpa using actualRNFieldTotal_homogeneous R T hComm (B i).col (B i).m (B i).K (B i).nonneg (B i).bound (-1) (hBar i) v
  parity:=F.parity
  conjugate:=F.conjugate
  involutive:=F.involutive
  same:=F.same
  form i:=(F.point i).form
  adjoint i x u v:=actualRNPointForm_adjoint (F.point i).form (F.point (F.conjugate i)).form x u v (fun j k=>F.pointAdj i x j k u v)
  smear i f:=(F.forward i f).core (F.back i f) (F.dagger i f)
  sample i f hf u v:=actualRNFieldPointSample R (F.point i).form (F.forward i f).cols
    (F.forward i f).m (F.forward i f).K (F.forward i f).Knonneg (F.forward i f).Kbound (F.point i).cont f hf u v (F.sample i f hf · · u v)
  odd_even i f v:=by
    change actualRNFieldTotal R (F.forward i f).cols ⟨T v,actualRNGrade_preserves R T hComm v⟩ =
      (if F.parity i then -T else T) (actualRNFieldTotal R (F.forward i f).cols v)
    have hh:=actualRNFieldTotal_homogeneous R T hComm (F.forward i f).cols (F.forward i f).m (F.forward i f).K (F.forward i f).Knonneg (F.forward i f).Kbound
      (actualRNFieldParityScalar (F.parity i)) (hHom i f) v
    cases hb:F.parity i <;> simpa [actualRNFieldParityScalar,hb] using hh
  localPair i j f g hf hg hap:=by
    have h:=actualRNGraphLaw_local R (F.forward i f).act (F.forward j g).act (actualRNFieldParityScalar (F.parity i && F.parity j))
      (fun r=>(F.forward i f).M r+2) (fun r=>(F.forward j g).M r+2)
      (fun r=>2*(F.forward i f).L r) (fun r=>2*(F.forward j g).L r)
      (fun r=>by exact mul_nonneg (by norm_num) ((F.forward i f).Lnonneg r)) (fun r=>by exact mul_nonneg (by norm_num) ((F.forward j g).Lnonneg r))
      (F.forward i f).bound (F.forward j g).bound (F.localBand i j f g hf hg hap)
    change (F.forward i f).act*(F.forward j g).act= if F.parity i && F.parity j then -((F.forward j g).act*(F.forward i f).act) else (F.forward j g).act*(F.forward i f).act
    cases hp:F.parity i && F.parity j
    · simpa only [actualRNFieldParityScalar,hp,Bool.false_eq_true,if_false,one_smul] using h
    · change (F.forward i f).act*(F.forward j g).act=-((F.forward j g).act*(F.forward i f).act)
      rw [←neg_one_smul ℂ ((F.forward j g).act*(F.forward i f).act)]
      simpa only [actualRNFieldParityScalar,hp,if_true] using h

#print axioms XuGap.ActualRNPointRegister.form
#print axioms XuGap.actualRNContinuumFields
end XuGap
