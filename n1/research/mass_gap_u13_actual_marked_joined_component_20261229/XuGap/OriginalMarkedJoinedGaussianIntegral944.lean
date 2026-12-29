import XuGap.OriginalMarkedJoinedGaussianFactor944

/-! Original (11.9) first component gas: two actual held-sector
coefficient functions integrate independently ONLY after the true
complete support graph gives zero selected Gaussian cross entries.
Actual absolute integrability is explicit, signed complex reads
are never treated as probabilities. -/
noncomputable section
namespace XuGap.MagneticGrid
open Matrix Finset MeasureTheory
open XuGap.Sprint19
variable {I₁ I₂ G R V C Label:Type}
  [Fintype I₁] [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂]
  [DecidableEq G] [Fintype R] [Fintype V] [DecidableEq C]

def originalJoinedDensity944 {I:Type} [Fintype I] [DecidableEq I]
    (Q:Matrix I I ℝ) (b:ℂ) (x:I→ℝ):ℂ :=
  Complex.exp (-b*(originalRealQuadratic944 Q x:ℂ)/2) /
    originalComplexPartition944 Q b

theorem originalJoinedMarkedGaussianIntegral944
    (w:Windows (I₁⊕I₂) G) (A:Rows G R)
    (a:V→OriginalJoinedFactor944 G Label) (p:V→C)
    (hp:∀ v u,p v=p u ↔
      (mixedPackingGraph944 (fun v=>(a v).complete)).Reachable v u)
    (owner:(I₁⊕I₂)→V) (hW:∀ i,w.patch i⊆(a (owner i)).numerical)
    (h:∀ i:I₁,∀ j:I₂,p (owner (.inl i))≠p (owner (.inr j)))
    (hC:(w.cov A).PosDef) (b:ℂ) (hb:0<b.re)
    (f:(I₁→ℝ)→ℂ) (g:(I₂→ℝ)→ℂ)
    (hf:Integrable (fun x=>originalJoinedDensity944 ((w.cov A).toBlocks₁₁)⁻¹ b x*f x))
    (hg:Integrable (fun y=>originalJoinedDensity944 ((w.cov A).toBlocks₂₂)⁻¹ b y*g y)):
    (∫ z:(I₁⊕I₂)→ℝ,originalJoinedDensity944 (w.cov A)⁻¹ b z *
      (f (fun i=>z (.inl i))*g (fun j=>z (.inr j)))) =
      (∫ x,originalJoinedDensity944 ((w.cov A).toBlocks₁₁)⁻¹ b x*f x) *
      (∫ y,originalJoinedDensity944 ((w.cov A).toBlocks₂₂)⁻¹ b y*g y) :=by
  let F:=fun z:(I₁⊕I₂)→ℝ=>originalJoinedDensity944 (w.cov A)⁻¹ b z *
      (f (fun i=>z (.inl i))*g (fun j=>z (.inr j)))
  let f1:=fun x=>originalJoinedDensity944 ((w.cov A).toBlocks₁₁)⁻¹ b x*f x
  let g1:=fun y=>originalJoinedDensity944 ((w.cov A).toBlocks₂₂)⁻¹ b y*g y
  let E:((I₁⊕I₂)→ℝ) ≃ᵐ ((I₁→ℝ)×(I₂→ℝ)):=
    MeasurableEquiv.sumPiEquivProdPi (fun _=>ℝ)
  have hmeasure:=volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : I₁⊕I₂=>ℝ)
  have he(x:I₁→ℝ)(y:I₂→ℝ):F (Sum.elim x y)=f1 x*g1 y:=by
    dsimp [F,f1,g1,originalJoinedDensity944]
    rw [originalJoinedMarkedGaussianFactor944 w A a p hp owner hW h hC b hb x y]
    ring
  have hchange:(∫ z,F z)=(∫ z:(I₁→ℝ)×(I₂→ℝ),F (Sum.elim z.1 z.2) ∂volume.prod volume):=by
    rw [←Measure.volume_eq_prod]
    exact (hmeasure.integral_comp' F).symm
  have hprod:Integrable (fun z:(I₁→ℝ)×(I₂→ℝ)=>F (Sum.elim z.1 z.2)) (volume.prod volume):=by
    simp_rw [he]
    exact hf.mul_prod hg
  change (∫ z,F z)=(∫ x,f1 x)*(∫ y,g1 y)
  rw [hchange]
  simp_rw [he]
  exact integral_prod_mul f1 g1

#print axioms originalJoinedMarkedGaussianIntegral944
end XuGap.MagneticGrid
