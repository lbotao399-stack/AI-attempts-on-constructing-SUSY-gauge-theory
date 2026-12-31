import XuGap.ActualU2OccupiedFunctionalWard
import XuGap.ActualU2GaussianIntegralRead
import XuGap.ActualU2GaussianWardUniqueness
namespace XuGap.ActualU2PairWardTransfer
noncomputable section
open scoped Matrix BigOperators
open ActualU2ExteriorBerezin ActualU2BerezinAnnihilation ActualU2ExteriorCAR ActualU2ExteriorGaussianExpansion
open ActualU2GaussianExpWard ActualU2GaussianIntegralRead ActualU2GaussianWardUniqueness
open ActualU2PairParticleHole ActualU2LinearParticleHole ActualU2FieldExteriorRepresentation
open ActualU2PhysicalTopFunctional ActualU2OccupiedFunctionalWard ActualU2ReferenceBra
open CliffordAlgebra
variable {p K:ℕ}
def flattenToPair (p:ℕ):Vec (p*2)→ₗ[ℂ]PVec p where
  toFun f i:=f (finProdFinEquiv i)
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
theorem flatten_basis (i:Fin (p*2)):
    flattenToPair p (basisV i)=basisVec (finProdFinEquiv.symm i) := by
  funext j
  change basisV i (finProdFinEquiv j)=basisVec (finProdFinEquiv.symm i) j
  simp [basisV,basisVec,Pi.single_apply,←Equiv.eq_symm_apply]
theorem flatten_projection (i:Fin (p*2)):
    (LinearMap.proj (finProdFinEquiv.symm i):Module.Dual ℂ (PVec p)).comp (flattenToPair p)=
      LinearMap.proj i := by
  apply LinearMap.ext
  intro v
  change v (finProdFinEquiv (finProdFinEquiv.symm i))=v i
  rw [Equiv.apply_symm_apply]
theorem exterior_contr_map_general {V W:Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (P:V→ₗ[ℂ]W) (d:Module.Dual ℂ W) (x:ExteriorAlgebra ℂ V):
    ExteriorAlgebra.map P (annihilation (d.comp P) x)=annihilation d (ExteriorAlgebra.map P x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap c =>
    simp only [annihilation_apply,contractLeft_algebraMap,map_zero,(ExteriorAlgebra.map P).commutes]
  | add x y hx hy => simp only [map_add,hx,hy]
  | ι_mul x u hx =>
    simp only [annihilation_apply,contractLeft_ι_mul,map_sub,map_smul,map_mul,ExteriorAlgebra.map_apply_ι,LinearMap.comp_apply]
    simp only [annihilation_apply] at hx
    rw [hx]
def rawFunctionalFlat (plus:Fin p→Bool) (e:Fin K≃PlusSlot plus) (ψ:PFock p):Ext (p*2)→ₗ[ℂ]ℂ :=
  (rawFunctional plus e ψ).comp (ExteriorAlgebra.map (flattenToPair p)).toLinearMap
theorem rawFunctionalFlat_ward (plus:Fin p→Bool) (e:Fin K≃PlusSlot plus) (ψ:PFock p)
    (A:Matrix (Fin (p*2)) (Fin (p*2)) ℂ) (Ap:PVec p→ₗ[ℂ]PVec p)
    (hA:∀ v,flattenToPair p (A *ᵥ v)=Ap (flattenToPair p v))
    (hY:∀ v,yDual plus (dualOf v) ψ=fieldLinear plus (Ap v) ψ)
    (i:Fin (p*2)) (x:Ext (p*2)):
    rawFunctionalFlat plus e ψ (annihilation (LinearMap.proj i) x)=
      rawFunctionalFlat plus e ψ (creation (A *ᵥ basisV i) x) := by
  change rawFunctional plus e ψ (ExteriorAlgebra.map (flattenToPair p) (annihilation (LinearMap.proj i) x))=
    rawFunctional plus e ψ (ExteriorAlgebra.map (flattenToPair p) (creation (A *ᵥ basisV i) x))
  rw [←flatten_projection i,exterior_contr_map_general]
  rw [←dualOf_basis,raw_functional_ward plus e ψ Ap hY]
  change _ = rawFunctional plus e ψ (ExteriorAlgebra.map (flattenToPair p) (ExteriorAlgebra.ι ℂ (A *ᵥ basisV i)*x))
  rw [map_mul,ExteriorAlgebra.map_apply_ι,hA,flatten_basis,creation_apply]
theorem rawFunctionalFlat_top (plus:Fin p→Bool) (e:Fin K≃PlusSlot plus) (ψ:PFock p):
    rawFunctionalFlat plus e ψ (ExteriorAlgebra.ιMulti ℂ (p*2) (Pi.basisFun ℂ (Fin (p*2))))=
      topFunctional plus e ψ := by
  change rawFunctional plus e ψ (ExteriorAlgebra.map (flattenToPair p)
      (ExteriorAlgebra.ιMulti ℂ (p*2) (Pi.basisFun ℂ (Fin (p*2)))))=_
  rw [ExteriorAlgebra.map_apply_ιMulti]
  have he : (flattenToPair p) ∘ Pi.basisFun ℂ (Fin (p*2)) = fun j=>basisVec (finProdFinEquiv.symm j) := by
    funext j
    simpa [Function.comp_def,Pi.basisFun_apply,basisV] using flatten_basis (p:=p) j
  rw [he]
  rfl

theorem gaussianIntegralAt_ward_even {N m:ℕ} (hN:N=2*m)
    (A:Matrix (Fin N) (Fin N) ℂ) (hsk:Aᵀ= -A) (i:Fin N) (x:Ext N):
    gaussianIntegralAt A m (annihilation (LinearMap.proj i) x)=
      gaussianIntegralAt A m (creation (A *ᵥ basisV i) x) := by
  subst N
  exact gaussian_integral_ward A hsk i x
theorem gaussianIntegralAt_top_even {N m:ℕ} (hN:N=2*m)
    (A:Matrix (Fin N) (Fin N) ℂ):
    gaussianIntegralAt A m (ExteriorAlgebra.ιMulti ℂ N (Pi.basisFun ℂ (Fin N)))=1 := by
  subst N
  exact gaussian_integral_top A
theorem occupied_raw_equals_gaussian_flat (plus:Fin p→Bool) (e:Fin K≃PlusSlot plus) (ψ:PFock p)
    (A:Matrix (Fin (p*2)) (Fin (p*2)) ℂ) (hsk:Aᵀ= -A) (Ap:PVec p→ₗ[ℂ]PVec p)
    (hA:∀ v,flattenToPair p (A *ᵥ v)=Ap (flattenToPair p v))
    (hY:∀ v,yDual plus (dualOf v) ψ=fieldLinear plus (Ap v) ψ)
    (htop:topFunctional plus e ψ=1):
    rawFunctionalFlat plus e ψ=gaussianIntegralAt A p := by
  apply gaussian_ward_unique (p*2) A.mulVecLin
  · intro i x
    simpa [Pi.basisFun_apply,basisV,Matrix.mulVecLin_apply] using rawFunctionalFlat_ward plus e ψ A Ap hA hY i x
  · intro i x
    simpa [Pi.basisFun_apply,basisV,Matrix.mulVecLin_apply] using gaussianIntegralAt_ward_even (Nat.mul_comm p 2) A hsk i x
  · rw [rawFunctionalFlat_top,htop]
    exact (gaussianIntegralAt_top_even (Nat.mul_comm p 2) A).symm
#print axioms flatten_basis
#print axioms flatten_projection
#print axioms exterior_contr_map_general
#print axioms rawFunctionalFlat_ward
#print axioms rawFunctionalFlat_top
#print axioms occupied_raw_equals_gaussian_flat
end
end XuGap.ActualU2PairWardTransfer
