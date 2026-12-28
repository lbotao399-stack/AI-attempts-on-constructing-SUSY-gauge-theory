import XuGap.NativeMagneticSmoothCoercivity947
namespace XuGap.NativeMagneticPhysicalFloor947
noncomputable section
open MeasureTheory
open scoped InnerProductSpace Matrix
open XuGap.MagneticSpin947 XuGap.MagneticCoverDescent947 XuGap.MagneticMeasureBounds947
open XuGap.NativeMagneticColorL2947 XuGap.NativeMagneticColorPerturbL2947
open XuGap.NativeMagneticPhysicalPerturb947 XuGap.NativeMagneticNeutralLift947 XuGap.NativeMagneticPerturbBound947
open XuGap.MagneticGammaHermitian947

theorem colorsOf_add (p n z p' n' z':HaarRect→Spin)
    (hp:MemLp p 2 mu) (hn:MemLp n 2 mu) (hz:MemLp z 2 mu)
    (hp':MemLp p' 2 mu) (hn':MemLp n' 2 mu) (hz':MemLp z' 2 mu):
    colorsOf (p+p') (n+n') (z+z') (hp.add hp') (hn.add hn') (hz.add hz')=
      colorsOf p n z hp hn hz+colorsOf p' n' z' hp' hn' hz':=by
  apply PiLp.ext
  intro i
  fin_cases i
  · rfl
  · rfl
  · change ((Real.sqrt 2:ℝ):ℂ) • rowOf (z+z') (hz.add hz') =
      ((Real.sqrt 2:ℝ):ℂ) • rowOf z hz+((Real.sqrt 2:ℝ):ℂ) • rowOf z' hz'
    rw [←smul_add]
    rfl

namespace SmoothOpposite

def vActual (u:SmoothOpposite):ColorL2 :=
  let h:=perturb_rows_mem u.pRow u.nRow u.zRow u.pRow_cont u.nRow_cont u.zRow_cont
  colorsOf _ _ _ h.1 h.2.1 h.2.2

theorem perturbation_split (u:SmoothOpposite):u.vActual=u.vLow+u.vHigh:=by
  let h:=perturb_rows_mem u.pRow u.nRow u.zRow u.pRow_cont u.nRow_cont u.zRow_cont
  let hL:=perturb_rows_mem (fun _=>0) (fun _=>0) (fun _=>u.zLow) continuous_const continuous_const continuous_const
  let hH:=perturb_rows_mem u.pRow u.nRow u.zHigh u.pRow_cont u.nRow_cont u.zHigh_cont
  have eP:(fun x=>chargedVariationPlus (phiHaar x) (u.zRow x))=
      (fun x=>chargedVariationPlus (phiHaar x) u.zLow)+(fun x=>chargedVariationPlus (phiHaar x) (u.zHigh x)):=by
    funext x
    change chargedVariationPlus (phiHaar x) (u.zRow x)=chargedVariationPlus (phiHaar x) u.zLow+chargedVariationPlus (phiHaar x) (u.zRow x-u.zLow)
    unfold chargedVariationPlus
    change _ • (gammaCLM 0) (u.zRow x)=_ • (gammaCLM 0) u.zLow+_ • (gammaCLM 0) (u.zRow x-u.zLow)
    rw [map_sub,smul_sub]
    abel
  have eN:(fun x=>chargedVariationMinus (phiHaar x) (u.zRow x))=
      (fun x=>chargedVariationMinus (phiHaar x) u.zLow)+(fun x=>chargedVariationMinus (phiHaar x) (u.zHigh x)):=by
    funext x
    change chargedVariationMinus (phiHaar x) (u.zRow x)=chargedVariationMinus (phiHaar x) u.zLow+chargedVariationMinus (phiHaar x) (u.zRow x-u.zLow)
    unfold chargedVariationMinus
    change _ • (gammaCLM 0) (u.zRow x)=_ • (gammaCLM 0) u.zLow+_ • (gammaCLM 0) (u.zRow x-u.zLow)
    rw [map_sub,smul_sub]
    abel
  have eZ:(fun x=>neutralVariation (phiHaar x) (u.pRow x) (u.nRow x))=
      (fun x=>neutralVariation (phiHaar x) 0 0)+(fun x=>neutralVariation (phiHaar x) (u.pRow x) (u.nRow x)):=by
    funext x
    change neutralVariation (phiHaar x) (u.pRow x) (u.nRow x)=neutralVariation (phiHaar x) 0 0+neutralVariation (phiHaar x) (u.pRow x) (u.nRow x)
    have hg:gamma 0 (0:Spin)=0:=(gammaCLM 0).map_zero
    simp [neutralVariation,hg]
  unfold vActual vLow vHigh
  rw [←colorsOf_add]
  apply PiLp.ext
  intro i
  fin_cases i
  · change rowOf _ h.1=rowOf _ (hL.1.add hH.1)
    exact (MemLp.toLp_eq_toLp_iff _ _).mpr (Filter.Eventually.of_forall (congrFun eP))
  · change rowOf _ h.2.1=rowOf _ (hL.2.1.add hH.2.1)
    exact (MemLp.toLp_eq_toLp_iff _ _).mpr (Filter.Eventually.of_forall (congrFun eN))
  · change ((Real.sqrt 2:ℝ):ℂ) • rowOf _ h.2.2=((Real.sqrt 2:ℝ):ℂ) • rowOf _ (hL.2.2.add hH.2.2)
    congr 1
    exact (MemLp.toLp_eq_toLp_iff _ _).mpr (Filter.Eventually.of_forall (congrFun eZ))

theorem physical_perturbedD (u:SmoothOpposite) (eps:ℝ):
    u.perturbedD eps=u.d0+eps•u.vActual:=by rw [perturbedD,u.perturbation_split]

/-- Actual physical smooth opposite sector of the alternative P
reference, with one and the same fixed smooth Hermitian perturbation.
No abstract index or kernel premise is introduced. -/
theorem physical_coercivity_uniform:
    ∃ eps delta:ℝ,0<eps ∧ 0<delta ∧ ∀ u:SmoothOpposite,delta*‖u.original‖≤‖u.d0+eps•u.vActual‖:=by
  obtain ⟨eps,delta,heps,hδ,h⟩:=coercivity_uniform
  exact ⟨eps,delta,heps,hδ,fun u=>by rw [←physical_perturbedD]; exact h u⟩

end SmoothOpposite
end
end XuGap.NativeMagneticPhysicalFloor947
#print axioms XuGap.NativeMagneticPhysicalFloor947.colorsOf_add
#print axioms XuGap.NativeMagneticPhysicalFloor947.SmoothOpposite.perturbation_split
#print axioms XuGap.NativeMagneticPhysicalFloor947.SmoothOpposite.physical_perturbedD
#print axioms XuGap.NativeMagneticPhysicalFloor947.SmoothOpposite.physical_coercivity_uniform
