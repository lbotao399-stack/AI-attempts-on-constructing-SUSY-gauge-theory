import FreeModeBounds
import FreeWeylAllOrdersReadLite
import FreeWeylPDERowsLite
import WeylJetSymmetryLite

/-! Literal ordinary smooth-field Weyl jet producer. The differential
frame is the inverse of WvSymbol.momentum, not a separately chosen
Euclidean Pauli convention. Curvature rows invert WvSymbol exactly.
The finite coefficient certificate B2=U8 A/4 supplies the
Maxwell+Bianchi Weyl divergence, then index symmetry supplies all orders.
-/
noncomputable section
open scoped BigOperators Matrix
open LatticeGap LatticeDag LatticeDag.RingSplit.FreeModel
open XuGap.ActualFiniteSU2OverlapU01
namespace LinearJets.RadialGaussian
open Complex

def Drow(a b:Fin 2)(μ:Fin 4):ℂ:=
  (!![I,1,0,0;0,0,-I,1;0,0,-I,-1;-I,1,0,0] :
    Matrix (Fin 4)(Fin 4) ℂ) ⟨2*a.val+b.val,by omega⟩ μ /2

def diffWeyl(a b:Fin 2)(f:VectorField):VectorField:=fun x=>
  ∑ μ:Fin 4,Drow a b μ • partialD μ f x

def flatWeyl(ds:List(Fin 2×Fin 2))(f:VectorField):VectorField:=
  ds.foldr (fun i g=>diffWeyl i.1 i.2 g) f

def curvLeft(Φ:Smooth)(a b:Fin 2):VectorField:=
  let F:=curl Φ
  if a=0∧b=0 then fun x=>(1/4:ℂ) • (F 0 2 x+F 1 3 x+I•F 0 3 x-I•F 1 2 x)
  else if a=1∧b=1 then fun x=>(1/4:ℂ) • (F 0 2 x+F 1 3 x-I•F 0 3 x+I•F 1 2 x)
  else fun x=>(I/4:ℂ) • (F 0 1 x-F 2 3 x)

def curvRight(Φ:Smooth)(a b:Fin 2):VectorField:=
  let F:=curl Φ
  if a=0∧b=0 then fun x=>(1/4:ℂ) • (F 0 2 x-F 1 3 x-I•F 0 3 x-I•F 1 2 x)
  else if a=1∧b=1 then fun x=>(1/4:ℂ) • (F 0 2 x-F 1 3 x+I•F 0 3 x+I•F 1 2 x)
  else fun x=>(I/4:ℂ) • (F 0 1 x+F 2 3 x)

def spinLeft(Φ:Smooth)(j:Fin Φ.size)(a:Fin 2):VectorField:=
  Φ.ψ j ⟨a.val,by omega⟩
def spinRight(Φ:Smooth)(j:Fin Φ.size)(a:Fin 2):VectorField:=
  Φ.ψ j ⟨a.val+2,by omega⟩

/-- Literal inverse coordinate formula on the existing monomial momentum
symbols. The 1/2 is essential, because Drow is K2/2. -/
theorem Drow_inverse(a b:Fin 2):
    ∑ μ:Fin 4,Drow a b μ • LinearJets.momentum μ=μ a*μb b:=by
  fin_cases a <;> fin_cases b <;>
    simp[Drow,LinearJets.momentum,Fin.sum_univ_four,smul_smul] <;>
    module

def leftTensor(q r:ℕ)(F:(Fin q→Fin 2)→VectorField)(c:Fin 3)
    (x:Fin(r+q)→Fin 2)(y:Fin r→Fin 2):ℂ:=
  flatWeyl (List.ofFn fun i:Fin r=>(x(i.castAdd q),y i))
    (F(fun i:Fin q=>x(i.natAdd r))) 0 c

def rightTensor(q r:ℕ)(F:(Fin q→Fin 2)→VectorField)(c:Fin 3)
    (x:Fin r→Fin 2)(y:Fin(r+q)→Fin 2):ℂ:=
  flatWeyl (List.ofFn fun i:Fin r=>(x i,y(i.castAdd q)))
    (F(fun i:Fin q=>y(i.natAdd r))) 0 c

def curvLeftTensor(Φ:Smooth)(c:Fin 3)(r:ℕ):=(leftTensor 2 r
  (fun a=>curvLeft Φ(a 0)(a 1))c)
def curvRightTensor(Φ:Smooth)(c:Fin 3)(r:ℕ):=(rightTensor 2 r
  (fun a=>curvRight Φ(a 0)(a 1))c)
def spinLeftTensor(Φ:Smooth)(j:Fin Φ.size)(c:Fin 3)(r:ℕ):=(leftTensor 1 r
  (fun a=>spinLeft Φ j(a 0))c)
def spinRightTensor(Φ:Smooth)(j:Fin Φ.size)(c:Fin 3)(r:ℕ):=(rightTensor 1 r
  (fun a=>spinRight Φ j(a 0))c)

def readCurv(Φ:Smooth):Lett→ₗ[ℂ]ℂ:=
  ∑ c:Fin 3,((FreeWeylAllOrdersReadLite.leftRead 2(curvLeftTensor Φ c)).comp
    (LinearMap.fst ℂ Spin Spin)).comp(LinearMap.proj c)+
    ((FreeWeylAllOrdersReadLite.rightRead 2(curvRightTensor Φ c)).comp
    (LinearMap.snd ℂ Spin Spin)).comp(LinearMap.proj c)

def readSpin(Φ:Smooth):Lett→ₗ[ℂ](Fin Φ.size→ℂ):=
  LinearMap.pi fun j=>∑ c:Fin 3,
    ((FreeWeylAllOrdersReadLite.leftRead 1(spinLeftTensor Φ j c)).comp
      (LinearMap.fst ℂ Spin Spin)).comp(LinearMap.proj c)+
    ((FreeWeylAllOrdersReadLite.rightRead 1(spinRightTensor Φ j c)).comp
      (LinearMap.snd ℂ Spin Spin)).comp(LinearMap.proj c)

/-- Exact evaluated Weyl divergence, symmetry, and inverse field
binding. This is not an arbitrary chosen rank: the maps are the
literal smooth jets above, every derivative order selected by bidegree. -/
structure SmoothWeylReadLaws(Φ:Smooth):Prop where
  curvature : ∀ ds ρ σ c,readCurv Φ(packet true(.curv ds ρ σ,c))=
    flat ds(curl Φ ρ σ)0 c
  spinor : ∀ ds α c j,readSpin Φ(packet false(.gluino ds α,c))j=
    flat ds(Φ.ψ j α)0 c

def evenSmoothRead(Φ:Smooth):Lett→ₗ[ℂ]Smooth.Grassmann Φ.size:=
  (Algebra.linearMap ℂ _).comp(readCurv Φ)
def oddSmoothRead(Φ:Smooth):Lett→ₗ[ℂ]Smooth.Grassmann Φ.size:=
  (ExteriorAlgebra.ι ℂ).comp(readSpin Φ)

theorem smoothRead_com(Φ:Smooth):Com(evenSmoothRead Φ)(oddSmoothRead Φ):=by
  constructor
  · intro a b
    exact Algebra.commutes _ _
  constructor
  · intro a b
    exact Algebra.commutes _ _
  · intro a b
    unfold oddSmoothRead
    simp only[LinearMap.comp_apply]
    exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap ℂ _ _)

def smoothRead(Φ:Smooth):Alg→ₐ[ℂ]Smooth.Grassmann Φ.size:=
  LatticeDag.RingSplit.FreeModel.lift (evenSmoothRead Φ)(oddSmoothRead Φ)(smoothRead_com Φ)

theorem ordinary_evaluation_factor(Φ:Smooth)(h:SmoothWeylReadLaws Φ):
    (smoothRead Φ).comp symbol=linValue Φ:=by
  apply FreeAlgebra.hom_ext
  funext p
  rcases p with ⟨(⟨ds,ρ,σ⟩|⟨ds,α⟩),c⟩
  · simp [symbol,onFactor,linValue,leading,smoothRead,evenSmoothRead,←packet,h.curvature]
  · simp [symbol,onFactor,linValue,leading,smoothRead,oddSmoothRead,←packet,h.spinor]

theorem ordinaryKernel_of_literalWeyl
    (h:∀ Φ:Smooth,Φ.Free→SmoothWeylReadLaws Φ):OrdinaryFreeKernel:=by
  intro P hP Φ hΦ
  rw[←ordinary_evaluation_factor Φ(h Φ hΦ),AlgHom.comp_apply,hP,map_zero]

#print axioms LinearJets.RadialGaussian.Drow_inverse
#print axioms LinearJets.RadialGaussian.ordinaryKernel_of_literalWeyl
end LinearJets.RadialGaussian
