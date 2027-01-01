import ActualPortQuaternionicSpectralRoster432
import ActualPortHeatCFCPairRoster432
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
/-! A true complete paired orthogonal list supplied by the Hermitian
quaternionic construction is converted to one finite index roster
for the CFC decomposition. No independently chosen eigenbasis. -/
namespace Paper
open YM YM.CF Matrix Finset
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1100000
variable {n:Type*}[Fintype n][LinearOrder n]
theorem actualPortHeatPairInnerDot432(x y:ActualPortPairEuc432 n):
    dotProduct (fun i=>star (x i)) (fun i=>y i)=⟪x,y⟫_ℂ:=by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  exact dotProduct_comm _ _

theorem actualPortEigenPairCrossSym432(p q:ActualPortLabeledEigenPair432 n)
    (h:actualPortEigenPairCross432 p q):actualPortEigenPairCross432 q p:=by
  unfold actualPortEigenPairCross432 at h ⊢
  rcases h with ⟨h1,h2,h3,h4⟩
  refine ⟨?_,?_,?_,?_⟩
  · rw [←inner_conj_symm,h1]; simp
  · rw [←inner_conj_symm,h3]; simp
  · rw [←inner_conj_symm,h2]; simp
  · rw [←inner_conj_symm,h4]; simp

theorem actualPortHeatActualPairedCFC432(H J:Op n)(hH:H.IsHermitian)
    (hr:cc J=J)(hsk:Jᵀ= -J)(hJ:J*J= -1)(hHJ:H*J=J*cc H):
    ∃L:List (ActualPortLabeledEigenPair432 n),
      (∀p∈L,
        p.2.1∈Module.End.eigenspace (Matrix.toEuclideanLin H) (p.1:ℂ) ∧
        p.2.2∈Module.End.eigenspace (Matrix.toEuclideanLin H) (p.1:ℂ) ∧
        p.2.2= -actualPortPairEucAnti432 J p.2.1 ∧
        ⟪p.2.1,p.2.1⟫_ℂ=1 ∧ ⟪p.2.2,p.2.2⟫_ℂ=1 ∧ ⟪p.2.1,p.2.2⟫_ℂ=0) ∧
      L.Pairwise actualPortEigenPairCross432 ∧
      ∀f:ℝ→ℝ,cfc f H=∑i:Fin L.length,(f (L.get i).1:ℂ) •
        actualPortHeatPairProjection432 (fun j=>(L.get i).2.1 j) (fun j=>(L.get i).2.2 j):=by
  obtain ⟨L,hL,hCross,hSpan⟩:=actualPortQuaternionicFullSpectralRoster432 H J hH hr hsk hJ hHJ
  refine ⟨L,hL,hCross,fun f=>?_⟩
  let p:Fin L.length→ActualPortLabeledEigenPair432 n:=L.get
  let u:Fin L.length→n→ℂ:=fun i j=>(p i).2.1 j
  let v:Fin L.length→n→ℂ:=fun i j=>(p i).2.2 j
  let lam:Fin L.length→ℝ:=fun i=>(p i).1
  have hb:∀i j:Fin L.length,i≠j→actualPortEigenPairCross432 (p i) (p j):=by
    intro i j hij
    rcases lt_trichotomy i j with h|h|h
    · exact hCross.rel_get_of_lt h
    · exact (hij h).elim
    · exact actualPortEigenPairCrossSym432 _ _ (hCross.rel_get_of_lt h)
  have hu:∀i,H *ᵥ u i=(lam i:ℂ) • u i:=by
    intro i
    have hh:=(hL (p i) (List.get_mem L i)).1
    rw [Module.End.mem_eigenspace_iff] at hh
    ext j
    exact congrArg (fun w:ActualPortPairEuc432 n=>w j) hh
  have hv:∀i,H *ᵥ v i=(lam i:ℂ) • v i:=by
    intro i
    have hh:=(hL (p i) (List.get_mem L i)).2.1
    rw [Module.End.mem_eigenspace_iff] at hh
    ext j
    exact congrArg (fun w:ActualPortPairEuc432 n=>w j) hh
  have hUU:∀i j,dotProduct (fun k=>star (u i k)) (u j)=if i=j then 1 else 0:=by
    intro i j
    rw [actualPortHeatPairInnerDot432]
    by_cases hij:i=j
    · subst j;rw [if_pos rfl];exact (hL (p i) (List.get_mem L i)).2.2.2.1
    · rw [if_neg hij];exact (hb i j hij).1
  have hVV:∀i j,dotProduct (fun k=>star (v i k)) (v j)=if i=j then 1 else 0:=by
    intro i j
    rw [actualPortHeatPairInnerDot432]
    by_cases hij:i=j
    · subst j;rw [if_pos rfl];exact (hL (p i) (List.get_mem L i)).2.2.2.2.1
    · rw [if_neg hij];exact (hb i j hij).2.2.2
  have hUV:∀i j,dotProduct (fun k=>star (u i k)) (v j)=0:=by
    intro i j
    rw [actualPortHeatPairInnerDot432]
    by_cases hij:i=j
    · subst j;exact (hL (p i) (List.get_mem L i)).2.2.2.2.2
    · exact (hb i j hij).2.1
  have hVU:∀i j,dotProduct (fun k=>star (v i k)) (u j)=0:=by
    intro i j
    rw [actualPortHeatPairInnerDot432]
    by_cases hij:i=j
    · subst j;rw [←inner_conj_symm,(hL (p i) (List.get_mem L i)).2.2.2.2.2]; simp
    · exact (hb i j hij).2.2.1
  let w:Fin L.length⊕Fin L.length→ActualPortPairEuc432 n:=
    Sum.elim (fun i=>(p i).2.1) (fun i=>(p i).2.2)
  have hw:Set.range w={x:ActualPortPairEuc432 n|x∈actualPortEigenPairFlat432 L}:=by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      cases i with
      | inl i=>exact List.mem_flatMap.mpr ⟨p i,List.get_mem L i,by simp [w]⟩
      | inr i=>exact List.mem_flatMap.mpr ⟨p i,List.get_mem L i,by simp [w]⟩
    · intro hx
      obtain ⟨z,hz,hx⟩:=List.mem_flatMap.mp hx
      obtain ⟨i,hi⟩:=List.mem_iff_get.mp hz
      subst z
      simp at hx
      rcases hx with hx|hx
      · exact ⟨Sum.inl i,hx.symm⟩
      · exact ⟨Sum.inr i,hx.symm⟩
  have hs:∀x:n→ℂ,∃a b:Fin L.length→ℂ,x=(∑i,a i • u i)+(∑i,b i • v i):=by
    intro x
    let z:ActualPortPairEuc432 n:=(WithLp.equiv 2 (n→ℂ)).symm x
    have hz:z∈Submodule.span ℂ (Set.range w):=by rw [hw,hSpan];trivial
    obtain ⟨c,hc⟩:=(Submodule.mem_span_range_iff_exists_fun ℂ).mp hz
    rw [Fintype.sum_sum_type] at hc
    refine ⟨fun i=>c (Sum.inl i),fun i=>c (Sum.inr i),?_⟩
    ext j
    have hh:=congrArg (fun x:ActualPortPairEuc432 n=>x j) hc
    simpa [w,u,v,z,PiLp.add_apply,PiLp.smul_apply] using hh.symm
  exact actualPortHeatCFCPairRoster432 H hH f lam u v hu hv hUU hVV hUV hVU hs
end
end Paper
#print axioms Paper.actualPortHeatActualPairedCFC432
