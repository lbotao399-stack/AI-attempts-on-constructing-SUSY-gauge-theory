import ActualPortHeatPackedThermalRead432
import ActualPortHeatThermalList432
import ActualPortPackedHeatQuantization432
/-! Complete finite CFC packed marked receiver on one genuine paired
spectral roster. This combines exact native ket and PRE read, thermal
population and dimension-only weight before actual physical U,d
specialization. All stated Hermitian/quaternionic and fixed-cut data
must come from the same original field. No fitted comparison. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder InnerProductSpace
attribute [local instance] opCStarAlgebra
noncomputable section
set_option maxHeartbeats 2200000
variable {n:Type*}[Fintype n][LinearOrder n][Nonempty n][LinearOrder (n⊕n)]
theorem actualPortHeatPackedCFCRead432(cut:Finset n)(H J:Op n)
    (hH:IsSelfAdjoint H)(htr:trace H=0)(hJr:cc J=J)(hJ:Jᵀ= -J)(hJ2:J*J= -1)
    (hU:J*star J=1)(hB:Commute (cutM cutᶜ) J)(href:‖pf J cutᶜ‖=1)
    (hSupport:∀i j,j∉cut→(J*cutM cut) i j=0)
    (hHJ:Hᵀ*J=J*H)
    (L:List (ActualPortLabeledEigenPair432 n))
    (hL:∀p∈L,
      p.2.1∈Module.End.eigenspace (Matrix.toEuclideanLin H) (p.1:ℂ)∧
      p.2.2∈Module.End.eigenspace (Matrix.toEuclideanLin H) (p.1:ℂ)∧
      p.2.2= -actualPortPairEucAnti432 J p.2.1∧
      ⟪p.2.1,p.2.1⟫_ℂ=1∧⟪p.2.2,p.2.2⟫_ℂ=1∧⟪p.2.1,p.2.2⟫_ℂ=0)
    (hCross:L.Pairwise actualPortEigenPairCross432)
    (hCFC:∀f:ℝ→ℝ,cfc f H=∑i:Fin L.length,(f (L.get i).1:ℂ) •
      actualPortHeatPairP432 (actualPortHeatActualPair432 (L.get i)))
    (s:ℝ)(O:actualPortGrass432 n):
    let B:=cutM cutᶜ
    let C:=J*(B-(1-B))
    actualPortHeatPackedReader432 cut J hSupport O
      (acts (quant (cfc (fun x:ℝ=>Real.exp (s*x)) H)) (pairWave J))=
      ((2:ℝ)^(Fintype.card n/2)*Real.exp ((trace (cfc
        (fun x:ℝ=>Real.log (Real.cosh (s*x))) H)).re/2):ℝ) *
        actualPortBerezinLight432
          (actualPortGrassGaussian432 (actualPortAuxPreKernel432 C (C*(1-B)+
            J*((1/2:ℝ) • ((1:Op n)+cfc (fun x:ℝ=>Real.tanh (s*x)) H))))*
            actualPortAuxFirstAlg432 O):=by
  intro B C
  obtain ⟨hPair,hEach,hCross'⟩:=actualPortHeatActualRosterFacts432 H J hJr hJ hJ2 L hL hCross
  let l:=L.map fun p=>((Real.exp (2*(s*p.1)):ℂ),actualPortHeatActualPair432 p)
  have hsnd:l.map Prod.snd=L.map actualPortHeatActualPair432:=by simp [l,List.map_map,Function.comp_def]
  have hReal:∀e∈l,star e.1=e.1:=by
    intro e he;obtain ⟨p,hp,rfl⟩:=List.mem_map.mp he
    change star ((Real.exp (2*(s*p.1)):ℝ):ℂ)=((Real.exp (2*(s*p.1)):ℝ):ℂ)
    exact Complex.conj_ofReal _
  have ht:∀e∈l,1+e.1≠0:=by
    intro e he;obtain ⟨p,hp,rfl⟩:=List.mem_map.mp he
    change (1:ℂ)+(Real.exp (2*(s*p.1)):ℂ)≠0
    exact_mod_cast (ne_of_gt (by positivity:0<1+Real.exp (2*(s*p.1))))
  obtain ⟨hE,hT⟩:=actualPortHeatThermalList432 H J hH L hCFC s
  change ((l.map fun e=>e.1 • (actualPortHeatPairP432 e.2*J)).sum)=_ at hE
  change ((l.map fun e=>(e.1/(1+e.1)) • (J*actualPortHeatPairP432 e.2)).sum)=_ at hT
  have hP:∀p∈L,trace (actualPortHeatPairP432 (actualPortHeatActualPair432 p))=2:=by
    intro p hp
    exact (hEach _ (List.mem_map.mpr ⟨p,hp,rfl⟩)).2.1
  obtain ⟨hCard,hScalar⟩:=actualPortHeatActualRosterScalar432 H hH htr L hP hCFC s
  have hScalar':(l.map fun e=>(1:ℂ)+e.1).prod=
      (((2:ℝ)^(Fintype.card n/2)*Real.exp ((trace (cfc
        (fun x:ℝ=>Real.log (Real.cosh (s*x))) H)).re/2):ℝ):ℂ):=by
    unfold l
    simp only [List.map_map,Function.comp_def]
    rw [actualPortHeatRosterProdGet432]
    rw [actualPortHeatRosterProdGet432] at hScalar
    exact_mod_cast hScalar
  have hRead:=actualPortHeatPackedThermalRead432 cut J hJr hJ hJ2 hU hB href hSupport l hReal ht
    (by rw [hsnd];exact hPair) (by rw [hsnd];exact hEach) (by rw [hsnd];exact hCross') O
  rw [actualPortPackedHeatQuantization432 H J hH hJ2 hHJ,←hE]
  dsimp only at hRead
  rw [hScalar',hT] at hRead
  exact hRead
end
end Paper
#print axioms Paper.actualPortHeatPackedCFCRead432
