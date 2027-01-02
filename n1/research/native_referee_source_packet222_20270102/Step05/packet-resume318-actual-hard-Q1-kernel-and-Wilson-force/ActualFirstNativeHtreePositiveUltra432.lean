import ActualFirstNativeHtreeKernelUltra432
import ActualFirstNativeHardPhysicalUltraBase432
import ActualFirstNativeRootedBondLinearMap432
import ActualOldPhysicalReadClosureCore432
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! ActualFirstNativeUncutLtreeLinear432 exact physical source -/

/-! Literal actual first full uncut active tree column matrix.
True forest stored reads are omitted, all other raw hard color
coordinates retained. The actual native E1 map supplies its columns;
no independent Hessian, old single-grid precision or finite Csym. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualNativeGroupedPathPrice851
open scoped BigOperators Matrix
noncomputable section
variable (N M:ℕ+)(L J:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

def actualFirstNativeSignedHardLinearMap432(cutF:Paper.Lattice (N*2))(center:Paper.Lattice N)
    (h:ActualFirstSignedChannel432):ActualFirstNativePotential432 (N*2).val→ₗ[ℝ]ActualFirstNativePotential432 (N*2).val:=by
  let f:ActualFirstNativePotential432 (N*2).val→ₗ[ℝ]ActualFirstNativePotential432 (N*2).val:=
    LinearMap.pi fun e=>if h.2 e.1.2 then LinearMap.proj (actualFirstSignedFineNativeStored432 N cutF center h e.1,e.2)
    else -LinearMap.proj (actualFirstSignedFineNativeStored432 N cutF center h e.1,e.2)
  refine f.copy (actualFirstNativeSignedHardPotential432 N cutF center h) ?_
  funext A e
  change _=(if h.2 e.1.2 then LinearMap.proj (R:=ℝ) (φ:=fun _ :Link (N*2).val×Fin 3=>ℝ)
    (actualFirstSignedFineNativeStored432 N cutF center h e.1,e.2) else -LinearMap.proj
    (actualFirstSignedFineNativeStored432 N cutF center h e.1,e.2)) A
  unfold actualFirstNativeSignedHardPotential432
  split_ifs <;> rfl

def actualFirstNativeHardMidLinearMap432(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N):
    ActualFirstNativePotential432 (N*2).val→ₗ[ℝ]ActualFirstNativePotential432 N.val:=
  LinearMap.pi fun e=>
    let x:Site (N*2).val:=(siteEquiv (N*2) cutF).symm (Paper.fineSite (siteEquiv N cutN e.1.1))
    let ev(q:Link (N*2).val×Fin 3):ActualFirstNativePotential432 (N*2).val→ₗ[ℝ]ℝ:=LinearMap.proj q
    ev ((x,e.1.2),e.2)+ev ((advance x e.1.2,e.1.2),e.2)

def actualFirstNativeSharedQ1LinearMap432
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (h:ActualFirstSignedChannel432)(b:Link M.val)(col:Fin 3):
    ActualFirstNativePotential432 (N*2).val→ₗ[ℝ]ℝ:=
  let D:=actualFirstSharedSiteBondRecord432 N M L J (S h) hL hNM b
  (actualFirstRecordRootedBondLinearMap432 D).comp
    ((LinearMap.pi (fun e:Link N.val=>LinearMap.proj (R:=ℝ) (φ:=fun _ :Link N.val×Fin 3=>ℝ) (e,col))).comp
      ((actualFirstNativeHardMidLinearMap432 N cutF cutN).comp (actualFirstNativeSignedHardLinearMap432 N cutF (cutN+1) h)))

def actualFirstNativeUncutE1LinearMap432
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (κ:ℝ):
    ActualFirstNativePotential432 (N*2).val→ₗ[ℝ](ActualFirstNativeUncutRow432 N M→ℝ):=by
  let f:ActualFirstNativePotential432 (N*2).val→ₗ[ℝ](ActualFirstNativeUncutRow432 N M→ℝ):=
    LinearMap.pi fun r=>match r with
    | .inl p=>
      let x:=p.1.1
      let i:=orderedFaceAxis p.1.2 0
      let j:=orderedFaceAxis p.1.2 1
      let ev(q:Link (N*2).val×Fin 3):ActualFirstNativePotential432 (N*2).val→ₗ[ℝ]ℝ:=LinearMap.proj q
      ev ((x,i),p.2)+ev ((advance x i,j),p.2)-ev ((advance x j,i),p.2)-ev ((x,j),p.2)
    | .inr p=> -((1/Real.sqrt 384)*Real.sqrt κ) •
      actualFirstNativeSharedQ1LinearMap432 N M L J hL hNM cutF cutN S p.1 p.2.1 p.2.2
  refine f.copy (fun A=>actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ A 0) ?_
  funext A r
  cases r with
  | inl p=>rfl
  | inr p=>
    change (1/Real.sqrt 384)*Real.sqrt κ*(actualFirstNativeSignedCoarsePotential432 M p.1 0 p.2-
      actualFirstNativeSharedLinearQ1432 N M L J hL hNM cutF cutN S p.1 A p.2.1 p.2.2)=
      -((1/Real.sqrt 384)*Real.sqrt κ)*actualFirstNativeSharedLinearQ1432 N M L J hL hNM cutF cutN S p.1 A p.2.1 p.2.2
    have hz:actualFirstNativeSignedCoarsePotential432 M p.1 0 p.2=0:=by
      unfold actualFirstNativeSignedCoarsePotential432
      split_ifs <;> simp
    rw [hz]
    ring

def actualFirstNativeForestStored432(F:ActualAuxiliaryForestPaths (N*2).val):Finset (Link (N*2).val):=by
  classical
  exact Finset.univ.biUnion fun x:Site (N*2).val=>(actualRouteReads (F.root x) (F.route x)).toFinset

def actualFirstNativeTreeActive432(F:ActualAuxiliaryForestPaths (N*2).val):Finset (Link (N*2).val×Fin 3):=by
  classical
  exact Finset.univ.filter fun q=>q.1∉actualFirstNativeForestStored432 N F

def actualFirstNativeTreeExtend432(F:ActualAuxiliaryForestPaths (N*2).val)
    (x:↥(actualFirstNativeTreeActive432 N F)→ℝ):ActualFirstNativePotential432 (N*2).val:=by
  classical
  exact fun q=>if h:q∈actualFirstNativeTreeActive432 N F then x ⟨q,h⟩ else 0

theorem actualFirstNativeTreeExtendForestZero432(F:ActualAuxiliaryForestPaths (N*2).val)
    (x:↥(actualFirstNativeTreeActive432 N F)→ℝ)(y:Site (N*2).val)
    (e:Link (N*2).val)(he:e∈actualRouteReads (F.root y) (F.route y))(c:Fin 3):
    actualFirstNativeTreeExtend432 N F x (e,c)=0:=by
  classical
  have h:e∈actualFirstNativeForestStored432 N F:=Finset.mem_biUnion.mpr ⟨y,Finset.mem_univ _,List.mem_toFinset.mpr he⟩
  have hn:(e,c)∉actualFirstNativeTreeActive432 N F:=by
    intro hh
    exact (Finset.mem_filter.mp hh).2 h
  unfold actualFirstNativeTreeExtend432
  rw [dif_neg hn]

def actualFirstNativeUncutLtree432
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (κ:ℝ)(F:ActualAuxiliaryForestPaths (N*2).val):
    Matrix (ActualFirstNativeUncutRow432 N M) ↥(actualFirstNativeTreeActive432 N F) ℝ:=by
  classical
  exact fun r j=>actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ
    (actualFirstNativeTreeExtend432 N F (Pi.single j 1)) 0 r

def actualFirstNativeUncutHtree432
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (κ:ℝ)(F:ActualAuxiliaryForestPaths (N*2).val):
    Matrix ↥(actualFirstNativeTreeActive432 N F) ↥(actualFirstNativeTreeActive432 N F) ℝ:=
  let Ltree:=actualFirstNativeUncutLtree432 N M L J hL hNM cutF cutN S κ F
  Ltreeᵀ*Ltree

theorem actualFirstNativeUncutLtreeRead432
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (κ:ℝ)(F:ActualAuxiliaryForestPaths (N*2).val)(x:↥(actualFirstNativeTreeActive432 N F)→ℝ):
    actualFirstNativeUncutLtree432 N M L J hL hNM cutF cutN S κ F *ᵥ x=
      actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ (actualFirstNativeTreeExtend432 N F x) 0:=by
  classical
  let E:=actualFirstNativeUncutE1LinearMap432 N M L J hL hNM cutF cutN S κ
  let X:(↥(actualFirstNativeTreeActive432 N F)→ℝ)→ₗ[ℝ]ActualFirstNativePotential432 (N*2).val:=by
    let f:(↥(actualFirstNativeTreeActive432 N F)→ℝ)→ₗ[ℝ]ActualFirstNativePotential432 (N*2).val:=
      LinearMap.pi fun q=>if h:q∈actualFirstNativeTreeActive432 N F then LinearMap.proj (R:=ℝ) (φ:=fun _ :↥(actualFirstNativeTreeActive432 N F)=>ℝ) ⟨q,h⟩ else 0
    refine f.copy (actualFirstNativeTreeExtend432 N F) ?_
    funext y q
    change (if h:q∈actualFirstNativeTreeActive432 N F then y ⟨q,h⟩ else 0)=_
    change _=(if h:q∈actualFirstNativeTreeActive432 N F then LinearMap.proj (R:=ℝ)
      (φ:=fun _ :↥(actualFirstNativeTreeActive432 N F)=>ℝ) ⟨q,h⟩ else 0) y
    split_ifs <;> rfl
  let O:=E.comp X
  have hx:x=∑j:↥(actualFirstNativeTreeActive432 N F),x j • Pi.single j 1:=by
    funext k
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply,smul_eq_mul,Pi.single_apply]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hne
      rw [if_neg (Ne.symm hne),mul_zero]
    · intro hn
      exact (hn (Finset.mem_univ k)).elim
  have h:O x=∑j:↥(actualFirstNativeTreeActive432 N F),x j • O (Pi.single j 1):=by
    conv_lhs => rw [hx,map_sum]
    simp only [map_smul]
  funext r
  change ∑j,actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ
    (actualFirstNativeTreeExtend432 N F (Pi.single j 1)) 0 r*x j=O x r
  rw [h,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  change _=x j*actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ
    (actualFirstNativeTreeExtend432 N F (Pi.single j 1)) 0 r
  ring

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeUncutLtreeRead432
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeTreeExtendForestZero432

/-! ActualFirstNativeUncutHtreePosDef432 exact physical source -/

/-! Genuine finite full first native hard-fine active tree precision
positive on the same actual E1 source, with literal compound parent
root alignment and sufficiently large period for its actual routes.
This finite positive theorem alone is not a uniform-before-period
floor, which requires the true local per-edge price. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairCompatiblePair851
open scoped Matrix
noncomputable section
variable (N M:ℕ+)(L J:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualFirstNativeUncutHtreePosDef432
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (F:ActualAuxiliaryForestPaths (N*2).val)
    (R:ℕ)(hR:2*R<(N*2).val)(htreeR:2*F.bound+1≤R)(hconnR:2*L≤R)
    (hRoot:∀x,F.root x=actualFirstNativeHardRoot432 N cutF cutN
      (fineCenter L hL hNM (actualFirstNativeFinalParent432 N M L cutF cutN x)))
    (κ:ℝ)(hκ:0<κ):
    (actualFirstNativeUncutHtree432 N M L J hL hNM cutF cutN S κ F).PosDef:=by
  classical
  let M0:=actualFirstNativeUncutLtree432 N M L J hL hNM cutF cutN S κ F
  have hinj:Function.Injective M0.mulVec:=by
    intro x y hxy
    have hz:M0*ᵥ(x-y)=0:=by
      rw [Matrix.mulVec_sub,hxy,sub_self]
    change actualFirstNativeUncutLtree432 N M L J hL hNM cutF cutN S κ F *ᵥ(x-y)=0 at hz
    rw [actualFirstNativeUncutLtreeRead432] at hz
    have hzero:=actualFirstNativeUncutTreeKernel432 N M L J hL hNM cutF cutN S F R hR htreeR hconnR
      (actualFirstNativeTreeRootCaseFromParent432 N M L J hL hNM cutF cutN S F hRoot)
      κ hκ (actualFirstNativeTreeExtend432 N F (x-y))
      (fun w e he c=>actualFirstNativeTreeExtendForestZero432 N F (x-y) w e he c) hz
    have hx:x-y=0:=by
      funext j
      have h:=congrFun hzero j.val
      change (if hh:j.val∈actualFirstNativeTreeActive432 N F then (x-y) ⟨j.val,hh⟩ else 0)=0 at h
      rw [dif_pos j.property] at h
      exact h
    exact sub_eq_zero.mp hx
  have h:=Matrix.PosDef.conjTranspose_mul_self M0 hinj
  change (M0ᵀ*M0).PosDef
  have he:M0ᴴ=M0ᵀ:=by ext i j; rfl
  rw [he] at h
  exact h

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeUncutHtreePosDef432
