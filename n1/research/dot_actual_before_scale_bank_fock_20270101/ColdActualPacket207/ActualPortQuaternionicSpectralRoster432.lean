import ActualPortQuaternionicEigenspaceBasis432
import Mathlib.Analysis.Matrix.Spectrum
/-! Full finite paired spectral roster: choose exact quaternionic
pairs INSIDE each distinct real eigenspace, concatenate once over
the actual Hermitian eigenvalues, prove orthogonality across all
different eigenvalues and spanning of the entire physical space.
No arbitrary gauge-dependent phase in the raw Fock read is inferred. -/
namespace Paper
open YM YM.CF Matrix Finset
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 950000
variable {n:Type*}[Fintype n][DecidableEq n]
abbrev ActualPortLabeledEigenPair432(n:Type*):=ℝ×(ActualPortPairEuc432 n×ActualPortPairEuc432 n)

def actualPortEigenPairCross432(p q:ActualPortLabeledEigenPair432 n):Prop:=
  ⟪p.2.1,q.2.1⟫_ℂ=0∧⟪p.2.1,q.2.2⟫_ℂ=0∧
  ⟪p.2.2,q.2.1⟫_ℂ=0∧⟪p.2.2,q.2.2⟫_ℂ=0

def actualPortEigenPairFlat432(L:List (ActualPortLabeledEigenPair432 n)):List (ActualPortPairEuc432 n):=
  L.flatMap fun p=>[p.2.1,p.2.2]

theorem actualPortDistinctHermitianEigOrtho432(H:Op n)(hH:H.IsHermitian)
    (lam mu:ℝ)(hne:lam≠mu)(x y:ActualPortPairEuc432 n)
    (hx:x∈Module.End.eigenspace (Matrix.toEuclideanLin H) (lam:ℂ))
    (hy:y∈Module.End.eigenspace (Matrix.toEuclideanLin H) (mu:ℂ)):
    ⟪x,y⟫_ℂ=0:=by
  have hsym:=Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  have hne':(lam:ℂ)≠(mu:ℂ):=by exact_mod_cast hne
  have h:=hsym.orthogonalFamily_eigenspaces hne'
    ⟨x,hx⟩ ⟨y,hy⟩
  exact h

theorem actualPortQuaternionicPairRosterCross432(H J:Op n)(hH:H.IsHermitian)
    (P:ℝ→List (ActualPortPairEuc432 n×ActualPortPairEuc432 n))
    (hP:∀lam:ℝ,XuGap.ActualU2QuaternionicBasis.GoodPairs (actualPortPairEucAnti432 J)
      (Module.End.eigenspace (Matrix.toEuclideanLin H) (lam:ℂ)) (P lam))
    (s:List ℝ)(hs:s.Nodup):
    (s.flatMap fun lam=>(P lam).map fun p=>(lam,p)).Pairwise actualPortEigenPairCross432:=by
  induction s with
  | nil=>simp
  | cons lam s ih=>
    rw [List.flatMap_cons,List.pairwise_append]
    refine ⟨?_,ih (List.nodup_cons.mp hs).2,?_⟩
    · rw [List.pairwise_map]
      exact (hP lam).2.1
    · intro p hp q hq
      obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hp
      obtain ⟨mu,hmu,hq⟩:=List.mem_flatMap.mp hq
      obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hq
      have hne:lam≠mu:=fun e=>(List.nodup_cons.mp hs).1 (e.symm ▸ hmu)
      have hx1:=(hP lam).1 x hx
      have hy1:=(hP mu).1 y hy
      exact ⟨actualPortDistinctHermitianEigOrtho432 H hH lam mu hne _ _ hx1.1 hy1.1,
        actualPortDistinctHermitianEigOrtho432 H hH lam mu hne _ _ hx1.1 hy1.2.1,
        actualPortDistinctHermitianEigOrtho432 H hH lam mu hne _ _ hx1.2.1 hy1.1,
        actualPortDistinctHermitianEigOrtho432 H hH lam mu hne _ _ hx1.2.1 hy1.2.1⟩

theorem actualPortQuaternionicFullSpectralRoster432(H J:Op n)(hH:H.IsHermitian)
    (hr:cc J=J)(hsk:Jᵀ= -J)(hJ:J*J= -1)(hHJ:H*J=J*cc H):
    ∃L:List (ActualPortLabeledEigenPair432 n),
      (∀p∈L,
        p.2.1∈Module.End.eigenspace (Matrix.toEuclideanLin H) (p.1:ℂ) ∧
        p.2.2∈Module.End.eigenspace (Matrix.toEuclideanLin H) (p.1:ℂ) ∧
        p.2.2= -actualPortPairEucAnti432 J p.2.1 ∧
        ⟪p.2.1,p.2.1⟫_ℂ=1 ∧ ⟪p.2.2,p.2.2⟫_ℂ=1∧⟪p.2.1,p.2.2⟫_ℂ=0)∧
      L.Pairwise actualPortEigenPairCross432∧
      Submodule.span ℂ {v:ActualPortPairEuc432 n|v∈actualPortEigenPairFlat432 L}=⊤:=by
  classical
  choose P hP using fun lam:ℝ=>actualPortQuaternionicEigenspaceBasis432 H J hr hsk hJ hHJ lam
  let s:Finset ℝ:=Finset.univ.image hH.eigenvalues
  let L:List (ActualPortLabeledEigenPair432 n):=s.toList.flatMap fun lam=>(P lam).map fun p=>(lam,p)
  refine ⟨L,?_,actualPortQuaternionicPairRosterCross432 H J hH P hP s.toList s.nodup_toList,?_⟩
  · intro p hp
    obtain ⟨lam,hlam,hx⟩:=List.mem_flatMap.mp hp
    obtain ⟨x,hx',rfl⟩:=List.mem_map.mp hx
    exact (hP lam).1 x hx'
  · apply top_unique
    have hb:Submodule.span ℂ (Set.range hH.eigenvectorBasis.toBasis)=⊤:=hH.eigenvectorBasis.toBasis.span_eq
    rw [←hb]
    apply Submodule.span_le.mpr
    rintro x ⟨i,rfl⟩
    let lam:=hH.eigenvalues i
    have hlam:lam∈s.toList:=by
      rw [Finset.mem_toList]
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    have hx:hH.eigenvectorBasis i∈Module.End.eigenspace (Matrix.toEuclideanLin H) (lam:ℂ):=by
      rw [Module.End.mem_eigenspace_iff]
      ext j
      exact congrFun (hH.mulVec_eigenvectorBasis i) j
    have hs:Submodule.span ℂ {z:ActualPortPairEuc432 n|z∈XuGap.ActualU2QuaternionicBasis.pairFlat (P lam)}≤
        Submodule.span ℂ {z:ActualPortPairEuc432 n|z∈actualPortEigenPairFlat432 L}:=by
      apply Submodule.span_mono
      intro z hz
      obtain ⟨p,hp,hz⟩:=List.mem_flatMap.mp hz
      apply List.mem_flatMap.mpr
      exact ⟨(lam,p),List.mem_flatMap.mpr ⟨lam,hlam,List.mem_map.mpr ⟨p,hp,rfl⟩⟩,hz⟩
    exact hs ((hP lam).2.2.symm ▸ hx)

end
end Paper
#print axioms Paper.actualPortDistinctHermitianEigOrtho432
#print axioms Paper.actualPortQuaternionicPairRosterCross432
#print axioms Paper.actualPortQuaternionicFullSpectralRoster432
