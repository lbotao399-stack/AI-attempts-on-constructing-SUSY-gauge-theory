import ActualPrePointCanonicalPointLimit432
import ActualPrePointStrictChartRead432
import ActualPrePointGlobalChartRead432
import ActualPrePointFullRotatedRead432

/-! Literal selected point kernel from the actual transported
old spectrum and actual physical bounded two-sided heat rows
on the completed broad H. Local chart reads use the one W;
global read is the actual finite per-slot compact partition
of those same local reads. No independent G/point-value input.
-/
namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open Paper GoT GoT.Theory Complex Filter MeasureTheory
open scoped Topology ContDiff SchwartzMap BigOperators
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {H1 H2 : Type}
  [NormedAddCommGroup H1] [InnerProductSpace ℂ H1] [CompleteSpace H1]
  [NormedAddCommGroup H2] [InnerProductSpace ℂ H2] [CompleteSpace H2]

def actualSelectedPointKernel
    (o : Ops V) (J : H1≃ₗᵢ[ℂ] H2) (U : PoincareRep H1) (κ : ℝ→GoT.Test)
    (Ωold : H1) (A : ℝ→V→ₗ[ℂ] BoundedRow H2) : Points V :=
  actualPatchedKernel o (actualStrictKernel o J U κ (J Ωold) A)

/-- Final actual PointLimit record. The physical operands are
precisely the actual broad-H heat sandwich family, actual local
strict chart reads and their full compact word partition read,
actual selected W limits and true quotient label relations.
Smoothness and all-profile canonical limit are derived here,
rather than assumed as PointLimit fields. -/
theorem actualSelectedKernelPointLimit
    (o : Ops V) (J : H1≃ₗᵢ[ℂ] H2) (U : PoincareRep H1)
    (sp : U.SpectrumIn forwardCone) {κ : ℝ→GoT.Test} (hκ : Recon.IsHeat κ)
    (Ωold : H1) (stationary : ∀ a,U.trans a Ωold=Ωold)
    (A : ℝ→V→ₗ[ℂ] BoundedRow H2)
    (hA : ∀ ε>0,∀ d>0,∀ v,A (ε+d) v=
      actualHighHeat J U κ d*A ε v*actualHighHeat J U κ d)
    (W : Word V→ℂ) (S : ℕ→Word V→ℂ)
    (lim : ∀ w,Disjoined w→Tendsto (fun i=>S i w) atTop (𝓝 (W w)))
    (localRead : ∀ k (n : UnitDirection) (v : Fin k→V)
      (g : Fin k→Paper.Test) (ρ : (Fin k→Paper.Space)→ℝ),
      (∀ i,HasCompactSupport (g i)) →
      (∀ y,(∏ i,g i (y i))=(ρ y:ℂ)) →
      tsupport ρ⊆{y | strictTime (directionChart n y)} →
      Integrable (fun y=>ρ y • actualLocalKernel o
        (actualStrictKernel o J U κ (J Ωold) A) n y v) ∧
      (∫ y,ρ y • actualLocalKernel o
        (actualStrictKernel o J U κ (J Ωold) A) n y v)=
        W (List.ofFn fun i=>(v i,g i)))
    (globalRead : ∀ w,Disjoined w→
      W w=value (actualSelectedPointKernel o J U κ Ωold A) w)
    (nullZero : ∀ v,IsNull (actualSelectedPointKernel o J U κ Ωold A) v→v=0)
    (starRot : ∀ C D C' D' : TargetReconstruction.SL2,IsConj D C'→IsConj C D'→∀ v,
      o.star (o.rot (C,D) v)=o.rot (C',D') (o.star v)) :
    PointLimit o (pointsOf W) S := by
  let K := actualStrictKernel o J U κ (J Ωold) A
  have hstrict : ∀ k v,ContDiffOn ℝ ∞ (fun x=>K k x v) {x | strictTime x} :=
    actualStrictKernelSmooth o J U sp hκ Ωold stationary A hA
  have hsmooth := actualPatchedKernelFromPhysicalReads o K W hstrict localRead
  exact actualCanonicalPointLimitFromSelectedIntegral o W S
    (actualSelectedPointKernel o J U κ Ωold A) lim globalRead hsmooth nullZero starRot

/-- Stronger actual construction: the genuine local compact
strict-chart read and the actual selected-period laws imply
the global compact read by the proved finite per-slot partition.
No separate global-read, normalized-bump read, PointLimit,
or arbitrary profile estimate is assumed.
-/
theorem actualSelectedKernelPointLimitFromLocalReads
    (o : Ops V) (J : H1≃ₗᵢ[ℂ] H2) (U : PoincareRep H1)
    (sp : U.SpectrumIn forwardCone) {κ : ℝ→GoT.Test} (hκ : Recon.IsHeat κ)
    (Ωold : H1) (stationary : ∀ a,U.trans a Ωold=Ωold)
    (A : ℝ→V→ₗ[ℂ] BoundedRow H2)
    (hA : ∀ ε>0,∀ d>0,∀ v,A (ε+d) v=
      actualHighHeat J U κ d*A ε v*actualHighHeat J U κ d)
    (W : Word V→ℂ) (d : ℕ→ℝ) (S : ℕ→Word V→ℂ)
    (periods : PeriodicLaws o d S)
    (lim : ∀ w,Disjoined w→Tendsto (fun i=>S i w) atTop (𝓝 (W w)))
    (localRead : ∀ k (n : UnitDirection) (v : Fin k→V) (g : Fin k→Paper.Test),
      Disjoined (List.ofFn fun i=>(v i,g i))→
      (∀ x : Fin k→Paper.Space,(∀ i,x i∈tsupport (g i))→
        strictTime (directionChart n x))→
      W (List.ofFn fun i=>(v i,g i))=
        ∫ x : Fin k→Paper.Space,(∏ i,g i (x i))*actualLocalKernel o
          (actualStrictKernel o J U κ (J Ωold) A) n x v)
    (nullZero : ∀ v,IsNull (actualSelectedPointKernel o J U κ Ωold A) v→v=0)
    (starRot : ∀ C D C' D' : TargetReconstruction.SL2,
      IsConj D C'→IsConj C D'→∀ v,
      o.star (o.rot (C,D) v)=o.rot (C',D') (o.star v)) :
    PointLimit o (pointsOf W) S := by
  let K := actualStrictKernel o J U κ (J Ωold) A
  have hstrict : ∀ k v,ContDiffOn ℝ ∞ (fun x=>K k x v) {x | strictTime x} :=
    actualStrictKernelSmooth o J U sp hκ Ωold stationary A hA
  have hoverlap := actualOverlapFromFullLocalReads o K W hstrict localRead
  have hsmooth := actualPatchedKernelSmooth o K hstrict hoverlap
  obtain ⟨law,ℓ,hℓ,C,bound⟩ := Words.lawNode V o W d S periods lim
  have hread := actualGlobalChartRead o K W law hoverlap hsmooth localRead
  exact actualCanonicalPointLimitFromSelectedIntegral o W S
    (actualSelectedPointKernel o J U κ Ωold A) lim hread hsmooth nullZero starRot


/-- Actual final registration needs only the literal physical
strict-time compact read (the original sharp slab supplier)
and the already derived actual smeared Spin chart covariance.
All rotated charts, overlap, global read and all-profile
canonical limit are produced in this exact chain. -/
theorem actualSelectedKernelPointLimitFromStrictRead
    (o : Ops V) (J : H1≃ₗᵢ[ℂ] H2) (U : PoincareRep H1)
    (sp : U.SpectrumIn forwardCone) {κ : ℝ→GoT.Test} (hκ : Recon.IsHeat κ)
    (Ωold : H1) (stationary : ∀ a,U.trans a Ωold=Ωold)
    (A : ℝ→V→ₗ[ℂ] BoundedRow H2)
    (hA : ∀ ε>0,∀ d>0,∀ v,A (ε+d) v=
      actualHighHeat J U κ d*A ε v*actualHighHeat J U κ d)
    (W : Word V→ℂ) (d : ℕ→ℝ) (S : ℕ→Word V→ℂ)
    (periods : PeriodicLaws o d S)
    (lim : ∀ w,Disjoined w→Tendsto (fun i=>S i w) atTop (𝓝 (W w)))
    (cov : ∀ k (n : UnitDirection) (v : Fin k→V) (g : Fin k→Paper.Test),
      Disjoined (List.ofFn fun i=>(v i,g i))→
      W (List.ofFn fun i=>(o.rot (directionSpin n,1) (v i),directionTest n (g i)))=
        W (List.ofFn fun i=>(v i,g i)))
    (strictRead : ∀ k (v : Fin k→V) (g : Fin k→Paper.Test),
      Disjoined (List.ofFn fun i=>(v i,g i))→
      (∀ x : Fin k→Paper.Space,(∀ i,x i∈tsupport (g i))→strictTime x)→
      W (List.ofFn fun i=>(v i,g i))=
        ∫ x : Fin k→Paper.Space,(∏ i,g i (x i))*
          actualStrictKernel o J U κ (J Ωold) A k x v)
    (nullZero : ∀ v,IsNull (actualSelectedPointKernel o J U κ Ωold A) v→v=0)
    (starRot : ∀ C D C' D' : TargetReconstruction.SL2,
      IsConj D C'→IsConj C D'→∀ v,
      o.star (o.rot (C,D) v)=o.rot (C',D') (o.star v)) :
    PointLimit o (pointsOf W) S :=
  actualSelectedKernelPointLimitFromLocalReads o J U sp hκ Ωold stationary A hA
    W d S periods lim
    (actualFullRotatedCompactReads o (actualStrictKernel o J U κ (J Ωold) A) W cov strictRead)
    nullZero starRot


end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualSelectedKernelPointLimit

#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualSelectedKernelPointLimitFromLocalReads

#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualSelectedKernelPointLimitFromStrictRead
