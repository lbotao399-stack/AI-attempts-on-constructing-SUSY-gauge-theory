import ActualPortOriginalAuxPhysicalBasis432
import ActualPortOriginalMarkedPolynomial432

/-! Actual physical pre-shear exterior insertion at the native original
Elys mark. The block basis acts identically on sigma/lambda slots, so
the sigma-only input is the literal original Single coordinate exterior
polynomial. No unspecified reader mapping or gauge-dependent phase. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix Finset
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000

theorem actualPortAuxBlockSigmaEmb432 {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
    (S:Op n)(O:actualPortGrass432 n):
    ExteriorAlgebra.map ((actualPortAuxBlockBasis432 S)ᵀ).toLin'
      (ExteriorAlgebra.map (actualPortSigmaLinearEmb432 (n:=n)) O)=
      ExteriorAlgebra.map (actualPortSigmaLinearEmb432 (n:=n)) (ExteriorAlgebra.map (Sᵀ).toLin' O):=by
  have h:(ExteriorAlgebra.map ((actualPortAuxBlockBasis432 S)ᵀ).toLin').comp
      (ExteriorAlgebra.map (actualPortSigmaLinearEmb432 (n:=n)))=
      (ExteriorAlgebra.map (actualPortSigmaLinearEmb432 (n:=n))).comp
      (ExteriorAlgebra.map (Sᵀ).toLin'):=by
    apply ExteriorAlgebra.hom_ext
    ext i
    simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,AlgHom.comp_apply,ExteriorAlgebra.map_apply_ι]
    congr 1
    funext j
    cases j with
    | inl j=>
      simp [actualPortSigmaLinearEmb432,actualPortAuxBlockBasis432,Matrix.toLin'_apply,Matrix.mulVec,Fintype.sum_sum_type]
    | inr j=>
      simp [actualPortSigmaLinearEmb432,actualPortAuxBlockBasis432,Matrix.toLin'_apply,Matrix.mulVec,Fintype.sum_sum_type]
  exact congrArg (fun f:actualPortGrass432 n→ₐ[ℂ]actualPortGrass432 (n⊕n)=>f O) h

theorem actualPortAuxSigmaReindex432 {n m:Type*}[Fintype n][LinearOrder n][Fintype m][LinearOrder m]
    (e:n≃m)(O:actualPortGrass432 n):
    actualPortExteriorReindex432 (e.sumCongr e)
      (ExteriorAlgebra.map (actualPortSigmaLinearEmb432 (n:=n)) O)=
      ExteriorAlgebra.map (actualPortSigmaLinearEmb432 (n:=m)) (actualPortExteriorReindex432 e O):=by
  have h:(actualPortExteriorReindex432 (e.sumCongr e)).comp
      (ExteriorAlgebra.map (actualPortSigmaLinearEmb432 (n:=n)))=
      (ExteriorAlgebra.map (actualPortSigmaLinearEmb432 (n:=m))).comp
      (actualPortExteriorReindex432 e):=by
    apply ExteriorAlgebra.hom_ext
    ext i
    simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,AlgHom.comp_apply,
      ExteriorAlgebra.map_apply_ι,actualPortExteriorReindex432]
    congr 1
    funext j
    cases j <;> rfl
  exact congrArg (fun f:actualPortGrass432 n→ₐ[ℂ]actualPortGrass432 (m⊕m)=>f O) h

variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{Y:Pricing j L ho (YM.CF.Vault.Thread j)}{e:ℝ}

def actualPortPhysicalToOriginalSigma432 (N:Side)(O:actualPortGrass432 (Tx N (Fin 3))):
    actualPortGrass432 (Single N):=
  actualPortExteriorReindex432 (actualPortPhysicalSingleEquiv432 N)
    (ExteriorAlgebra.map ((actualPortColorChange432 N actualPortMajoranaColorUnit432).valᵀ).toLin' O)

theorem actualPortOriginalAuxSigma432 (N:Side)
    [LinearOrder (Tx N (Fin 3))][LinearOrder (Tx N (Fin 3)⊕Tx N (Fin 3))]
    [LinearOrder (Single N⊕Single N)]
    (O:actualPortGrass432 (Tx N (Fin 3))):
    actualPortPhysicalToOriginalAux432 N (ExteriorAlgebra.map (actualPortSigmaLinearEmb432 (n:=Tx N (Fin 3))) O)=
      ExteriorAlgebra.map (actualPortSigmaLinearEmb432 (n:=Single N)) (actualPortPhysicalToOriginalSigma432 N O):=by
  unfold actualPortPhysicalToOriginalAux432 actualPortPhysicalToOriginalSigma432
  let S : Op (Tx N (Fin 3)) := (actualPortColorChange432 N actualPortMajoranaColorUnit432).val
  let f := actualPortPhysicalSingleEquiv432 N
  have h1 := actualPortAuxBlockSigmaEmb432 S O
  have h2 := actualPortAuxSigmaReindex432 f (ExteriorAlgebra.map Sᵀ.toLin' O)
  exact (congrArg (actualPortExteriorReindex432 (f.sumCongr f)) h1).trans h2

theorem actualPortOriginalPhysicalMarkedPolynomial432
    [LinearOrder (Tx (CSide m B) (Fin 3))]
    [LinearOrder (Tx (CSide m B) (Fin 3)⊕Tx (CSide m B) (Fin 3))]
    [LinearOrder (Single (CSide m B)⊕Single (CSide m B))]:
    let N:=CSide m B
    ∃κ:ℂ,κ≠0 ∧ ∀ (P:Grasp Y B e)(k:P.roundZ≤N.val)
      (U:Skin m B)(hU:Guard U e)(X:Sheen m B)(O:actualPortGrass432 (Tx N (Fin 3))),
      κ*actualPortBerezinLight432 (actualPortGrassGaussian432
        (actualPortAuxBlockKernel432 (spin N (Fin 3) actualPortTargetChargeLight432)
          (spin N (Fin 3) actualPortTargetChargeLight432*(frame actualPortRealColorHom432 (links U) (northZ m B)).overlap))*
        ExteriorAlgebra.map (actualPortSigmaLinearEmb432 (n:=Tx N (Fin 3))) O)=
      actualPortMarkedNativeFiber432 (Tset N)ᶜ (postC X) (tickA N) [] *
      star (inner ℂ (mateK N)
        (acts (cc (actualPortNativeReaderAlg432 (Tset N)ᶜ (postC X*cutM (Tset N)ᶜ)
          (actualPortOriginalMarkedRightSupport432 X) (actualPortPhysicalToOriginalSigma432 N O))) (changeM P U firstM))):=by
  dsimp only
  obtain ⟨κ,hκ,h⟩:=actualPortOriginalAuxBasis432 (B:=B) (m:=m) (Y:=Y) (e:=e)
  refine ⟨κ,hκ,fun P k U hU X O=>?_⟩
  rw [←h P k U hU X (ExteriorAlgebra.map (actualPortSigmaLinearEmb432 (n:=Tx (CSide m B) (Fin 3))) O),
    actualPortOriginalAuxSigma432,actualPortOriginalMarkedPolynomial432 P k U hU X]
end
end Paper
#print axioms Paper.actualPortAuxBlockSigmaEmb432
#print axioms Paper.actualPortAuxSigmaReindex432
#print axioms Paper.actualPortOriginalAuxSigma432
#print axioms Paper.actualPortOriginalPhysicalMarkedPolynomial432
