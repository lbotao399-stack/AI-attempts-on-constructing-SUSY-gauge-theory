import XuGap.OriginalU10FixedSlabBack851
import XuGap.OriginalU10RawAdjointFromBack851
namespace XuGap.NativeSchwartz
noncomputable section
open MeasureTheory
open scoped NNReal InnerProductSpace ComplexConjugate
variable {V H ι:Type} [AddCommGroup V] [Module ℂ V]
 [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (F:ContinuumFields S.resolution ι)
 (M:ι→OriginalU06HeatFamily851 S)
 (hM:∀ i f,(F.smear i f).act=originalU06ActualSmear851 (M i) f)
 (i:ι) (r0 ε:ℝ) (h0:0<r0)
 (t:Momentum→ℝ) (y:Momentum→Momentum) (ht:Continuous t) (hy:Continuous y)
 (f:Momentum→ℂ) (hf:Continuous f) (hfc:HasCompactSupport f)
 (R:V→ₗ[ℂ]H) (TH:ℝ→Module.End ℂ V) (TX:Momentum→Module.End ℂ V)
 (hHeat:∀ r:ℝ,0≤r→∀ v:V,S.read (originalWordHeatSymbol851 r) (R v)=R (TH r v))
 (hMove:∀ y:Momentum,∀ v:V,S.move y (R v)=R (TX y v))
 (P Q:ℝ→V→V→ℂ)
 (hP:∀ r:ℝ,0<r→∀ u v:V,⟪R u,(M i).matrix r (R v)⟫_ℂ=P r u v)
 (hQ:∀ r:ℝ,0<r→∀ u v:V,⟪R u,(M (F.conjugate i)).matrix r (R v)⟫_ℂ=Q r u v)
 (A B:Module.End ℂ V)
variable (hA:∀ u v:V,⟪R u,R (A v)⟫_ℂ=∫ x,f x*P r0 (TX (-y x) (TH (originalU10SlabLeft851 r0 t x) u)) (TX (-y x) (TH (originalU10SlabRight851 r0 ε t x) v)) ∂volume)
 (hB:∀ u v:V,⟪R u,R (B v)⟫_ℂ=∫ x,conj (f x)*Q r0 (TX (-y x) (TH (originalU10SlabRight851 r0 ε t x) u)) (TX (-y x) (TH (originalU10SlabLeft851 r0 t x) v)) ∂volume)
include hM hHeat hMove hP hQ hA hB in
/-- Construct the original physical O and reflected B, with exact
original raw two prepend source identities. The two-word adjoint
relation used by Short's four-field variance is then forced. -/
theorem originalU10FixedSlabRaw851:
    (∀ u v:V,⟪R u,(originalU10FixedSlab851 (M i) r0 ε h0 t y ht hy f hf hfc) (R v)⟫_ℂ=⟪R u,R (A v)⟫_ℂ) ∧
    (∀ u v:V,⟪R (A u),R v⟫_ℂ=⟪R u,R (B v)⟫_ℂ):=by
  have hOphys (u v:H):⟪u,(originalU10FixedSlab851 (M i) r0 ε h0 t y ht hy f hf hfc) v⟫_ℂ=
    ∫ x,f x*⟪u,originalU10SlabPointKernel851 (M i) (originalU10SlabLeft851 r0 t x) r0 (originalU10SlabRight851 r0 ε t x) (y x) v⟫_ℂ ∂volume:=by
    unfold originalU10FixedSlab851
    rw [originalU10SlabPhysicalIntegral_read851]
    simp only [NNReal.coe_zero,add_zero]
  have hBphys (u v:H):⟪u,(originalU10FixedSlabBack851 F M i r0 ε h0 t y ht hy f hf hfc) v⟫_ℂ=
    ∫ x,conj (f x)*⟪u,originalU10SlabPointKernel851 (M (F.conjugate i)) (originalU10SlabRight851 r0 ε t x) r0 (originalU10SlabLeft851 r0 t x) (y x) v⟫_ℂ ∂volume:=by
    unfold originalU10FixedSlabBack851
    rw [originalU10SlabPhysicalIntegral_read851]
    simp only [NNReal.coe_zero,add_zero]
  have hRead:=originalU10SlabPhysicalOSRead851 (M i) R TH TX hHeat hMove P hP volume f
    (fun x=>(originalU10SlabLeft851 r0 t x:ℝ)) (fun _=>r0) (fun x=>(originalU10SlabRight851 r0 ε t x:ℝ)) y (fun x=>(originalU10SlabLeft851 r0 t x).property) (fun _=>h0) (fun x=>(originalU10SlabRight851 r0 ε t x).property)
    (originalU10FixedSlab851 (M i) r0 ε h0 t y ht hy f hf hfc) A hOphys hA
  have hBackRead:=originalU10SlabPhysicalOSRead851 (M (F.conjugate i)) R TH TX hHeat hMove Q hQ volume (fun x=>conj (f x))
    (fun x=>(originalU10SlabRight851 r0 ε t x:ℝ)) (fun _=>r0) (fun x=>(originalU10SlabLeft851 r0 t x:ℝ)) y (fun x=>(originalU10SlabRight851 r0 ε t x).property) (fun _=>h0) (fun x=>(originalU10SlabLeft851 r0 t x).property)
    (originalU10FixedSlabBack851 F M i r0 ε h0 t y ht hy f hf hfc) B hBphys hB
  exact ⟨hRead,originalU10RawAdjointFromBack851 R (originalU10FixedSlab851 (M i) r0 ε h0 t y ht hy f hf hfc) (originalU10FixedSlabBack851 F M i r0 ε h0 t y ht hy f hf hfc) A B hRead hBackRead
      (originalU10FixedSlab_back851 F M hM i r0 ε h0 t y ht hy f hf hfc)⟩
#print axioms originalU10FixedSlabRaw851
end
end XuGap.NativeSchwartz
