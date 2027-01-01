import ActualPortMarkedWholeWord432
import ActualPortGrassmannCongruence432
import ActualPortScaleGrassGeneric432
/-! Literal target ordinary lambda source scaling for the centered
to additive Gaussian conversion. Strength is one odd generator;
the even bilinear carries its original −6 contact, so scaling is
a² times the corrected field plus the exact scalar 6(a²−1).
No duplicated contact, independent renormalization, or continuum. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.Lattice YM.CF.Fock Matrix Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000
variable {N:Side}[LinearOrder (Tx N (Fin 3))]
local instance : DecidableEq (Tx N (Fin 3)) := LinearOrder.toDecidableEq
def actualPortTargetScaledLocal432(a:ℂ)(V:TargetNativeGaugeField (N*2))(x:Site N):
    ActualPortFieldLight432→actualPortGrass432 (Tx N (Fin 3))
  | .bilinear u=>a^2 • actualPortLocalTargetField432 V x (.bilinear u)+(6*(a^2-1)) • 1
  | .strength ρ σ α=>a • actualPortLocalTargetField432 V x (.strength ρ σ α)

theorem actualPortTargetScaleGen432(a:ℂ)(i:Tx N (Fin 3)):
    ExteriorAlgebra.map (a • (1:Op (Tx N (Fin 3)))).toLin'
      (actualPortGrassGen432 i)=a • actualPortGrassGen432 i:=by
  exact actualPortScaleGrassGenGeneric432 a i

theorem actualPortTargetScaleForm432(a:ℂ)(C:Op (Tx N (Fin 3))):
    ExteriorAlgebra.map (a • (1:Op (Tx N (Fin 3)))).toLin'
      (actualPortGrassForm432 C)=a^2 • actualPortGrassForm432 C:=by
  exact actualPortScaleGrassFormGeneric432 a C

theorem actualPortTargetAdditiveLocalScale432(a:ℂ)(V:TargetNativeGaugeField (N*2))(x:Site N)
    (l:ActualPortFieldLight432):
    ExteriorAlgebra.map (a • (1:Op (Tx N (Fin 3)))).toLin'
      (actualPortLocalTargetField432 V x l)=actualPortTargetScaledLocal432 a V x l:=by
  cases l with
  | strength ρ σ α=>
    change ExteriorAlgebra.map (a • (1:Op (Tx N (Fin 3)))).toLin'
      (∑i:Fin 3,actualPortTargetStrengthLight432 V x ρ σ i • actualPortGrassGen432 (x,α,i))=
      a • ∑i:Fin 3,actualPortTargetStrengthLight432 V x ρ σ i • actualPortGrassGen432 (x,α,i)
    rw [map_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_smul,actualPortTargetScaleGen432]
    simp [smul_smul,mul_comm]
  | bilinear u=>
    change ExteriorAlgebra.map (a • (1:Op (Tx N (Fin 3)))).toLin'
      ((2:ℂ) • actualPortGrassForm432 (actualPortLocalBilinearBlock432 N x (actualPortBilinearSpin432 u) 1)-6 • 1)=
      a^2 • ((2:ℂ) • actualPortGrassForm432 (actualPortLocalBilinearBlock432 N x (actualPortBilinearSpin432 u) 1)-6 • 1)+
        (6*(a^2-1)) • 1
    rw [map_sub,map_smul,map_nsmul,map_one,actualPortTargetScaleForm432]
    have hn:(6:ℕ) • (1:actualPortGrass432 (Tx N (Fin 3)))=
        (6:ℂ) • 1:=by exact (Nat.cast_smul_eq_nsmul (R:=ℂ) 6 _).symm
    rw [hn]
    module

theorem actualPortTargetAdditiveWordScale432(a:ℂ)(V:TargetNativeGaugeField (N*2))
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (w:List (Site N×ActualPortFieldLight432)):
    ExteriorAlgebra.map (a • (1:Op (Tx N (Fin 3)))).toLin'
      (actualPortTargetWord432 V Z w)=
      (w.map fun e=>∑l,Z e.2 l • actualPortTargetScaledLocal432 a V e.1 l).prod:=by
  unfold actualPortTargetWord432
  induction w with
  | nil=>simp
  | cons e w ih=>
    simp only [List.map_cons,List.prod_cons]
    rw [map_mul,map_sum,ih]
    congr 1
    apply Finset.sum_congr rfl
    intro l hl
    rw [map_smul,actualPortTargetAdditiveLocalScale432]

end
end Paper
#print axioms Paper.actualPortTargetAdditiveLocalScale432

#print axioms Paper.actualPortTargetAdditiveWordScale432
