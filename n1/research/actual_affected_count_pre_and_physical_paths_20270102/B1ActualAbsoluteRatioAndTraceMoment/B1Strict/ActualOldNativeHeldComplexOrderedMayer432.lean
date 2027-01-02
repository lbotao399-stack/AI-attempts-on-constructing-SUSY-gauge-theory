import ActualOldNativeHeldComplexRealComparison432
import ActualOldNativeRatioOrderedMayerLimit432
/-! Original actual held source ratio, same physical Gram/mean/window
and active coordinate roster. The complete ordered grouped Mayer
product recovers the actual complex energy ratio, up to retained
unit-modulus comparison Gaussian phase. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap Matrix XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851
 XuGap.ActualPhysicalWindowResidual851 XuGap.ActualSelectedWindowMean851
 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRowColQuadratic851 Filter
open scoped BigOperators Matrix Topology
noncomputable section
variable {n:ℕ}[NeZero n]{I R:Type}[Fintype I][DecidableEq I][Fintype R]
local notation "G" => Link n×Fin 3
theorem actualOldNativeHeldComplexOrderedMayer432(w:Windows I G)(A:Rows G R)(O:NativeWindowRoster G)
    (hG:(fullSelectedGram w A).PosDef)(hC:(actualSymCovariance (fullSelectedGram w A) O).PosDef)
    (hO:∀i:I,O.patch (w.loc i)=w.patch i)
    (e:I≃w.active)(he:∀i:I,(e i).val=w.loc i)(y:ℝ)(hy:0<y)(β:ℂ)(z:I→ℝ)
    (δ B:ℝ)(hδ:0≤δ)(hδ1:δ<1)(hB:0≤B)
    (hE:rowCap (fullSelectedGram w A*actualSymCovariance (fullSelectedGram w A) O-1) δ)
    (hA:rowCap (fullSelectedGram w A) B):
    let g:ℝ:=(Real.sqrt y)⁻¹
    let GG:=fullSelectedGram w A
    let j:=fullSelectedSource w A
    let d:=actualOldNativeSelectedAffineEnergy432 w A (actualHeldCoordinate w A g z)-
      actualOldNativeSelectedAffineEnergy432 w A (actualHeldCoordinate w A 0 (fun _=>0))
    let q:=originalRealQuadratic944 (w.cov A)⁻¹ z
    let phase:=((β.re:ℂ)-β)*(g:ℂ)^2*(q:ℂ)/2
    Tendsto (fun N=>Complex.exp phase*actualOldNativeRatioOrderedMayerProduct432 GG O j β g w.loc z N) atTop
      (𝓝 (Complex.exp (-β*(d:ℂ)+(β.re:ℂ)*(g:ℂ)^2*(q:ℂ)/2))) ∧ ‖Complex.exp phase‖=1:=by
  intro g GG j d q phase
  let loc:I↪G:=⟨fun i=>(e i).val,fun i k h=>e.injective (Subtype.ext h)⟩
  have hloc:loc=w.loc:=Function.Embedding.ext he
  let zz:=actualOldNativeActiveZeroExtension432 w.active e z
  let Rexp:ℂ:=-β*(g:ℂ)*((zz⬝ᵥ(GG*ᵥactualFullMean GG O j+j):ℝ):ℂ)+
        β*(g:ℂ)^2/2*((zz⬝ᵥ(((actualSymCovariance GG O)⁻¹-GG)*ᵥzz):ℝ):ℂ)
  have h:=actualOldNativeRatioOrderedMayerLimit432 GG O hC δ B hδ hδ1 hB hE hA j β g w.active e z
  change Tendsto (actualOldNativeRatioOrderedMayerProduct432 GG O j β g loc z) atTop (𝓝 (Complex.exp Rexp)) at h
  rw [hloc] at h
  obtain ⟨hex,hphase⟩:=actualOldNativeHeldComplexRealComparison432 w A O hG hC hO e he y hy β z
  change -β*(d:ℂ)+(β.re:ℂ)*(g:ℂ)^2*(q:ℂ)/2=Rexp+phase at hex
  refine ⟨?_,hphase⟩
  rw [hex,Complex.exp_add,mul_comm (Complex.exp Rexp) (Complex.exp phase)]
  exact h.const_mul (Complex.exp phase)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeHeldComplexOrderedMayer432
