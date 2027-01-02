import Step05ActualNativeTensorConcat432
import Step05ActualNativeTensorFiniteCombination432

/-! Source-local rooted/pinned mass closure for the exact same
ordered tensor coefficients. This is the finite algebra needed for
the literal direct F/E Wilson and ell Taylor products. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators
variable {R I X:Type}[Fintype R][Fintype I][DecidableEq I][PseudoMetricSpace X]
variable {k l:ℕ}

def rawTopNativeRootPinBound432(r0:R→X)(i0:I→X)(ρ:ℝ)(T:R→(Fin k→I)→ℝ)(B:ℝ):Prop:=
  0≤B ∧ (∀r,∑q:Fin k→I,rawTopNativeTensorRootWeight432 r0 i0 ρ T r q≤B)∧
  ∀s:Fin k,∀i:I,rawTopNativePinnedTensorMass432 r0 i0 ρ T s i≤B

theorem rawTopNativeRootPinWeak432(r0:R→X)(i0:I→X)(ρ σ:ℝ)(hρ:ρ≤σ)
    (T:R→(Fin k→I)→ℝ)(B:ℝ)(h:rawTopNativeRootPinBound432 r0 i0 σ T B):
    rawTopNativeRootPinBound432 r0 i0 ρ T B:=by
  have he(r:R)(q:Fin k→I):rawTopNativeTensorRootWeight432 r0 i0 ρ T r q≤
      rawTopNativeTensorRootWeight432 r0 i0 σ T r q:=by
    unfold rawTopNativeTensorRootWeight432
    exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _=>Real.exp_nonneg _)
      (fun t _=>Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hρ dist_nonneg))) (abs_nonneg _)
  refine ⟨h.1,fun r=>(Finset.sum_le_sum (fun q _=>he r q)).trans (h.2.1 r),?_⟩
  intro s i
  unfold rawTopNativePinnedTensorMass432
  refine (Finset.sum_le_sum (fun r _=>Finset.sum_le_sum (fun q _=>?_))).trans (h.2.2 s i)
  split <;> simp_all [he r q]

theorem rawTopNativeRootPinBoundMono432(r0:R→X)(i0:I→X)(ρ:ℝ)(T:R→(Fin k→I)→ℝ)(A B:ℝ)
    (h:rawTopNativeRootPinBound432 r0 i0 ρ T A)(hAB:A≤B):rawTopNativeRootPinBound432 r0 i0 ρ T B:=
  ⟨h.1.trans hAB,fun r=>(h.2.1 r).trans hAB,fun s i=>(h.2.2 s i).trans hAB⟩

theorem rawTopNativeRootPinConcat432(r0:R→X)(i0:I→X)(ρ:ℝ)
    (T:R→(Fin k→I)→ℝ)(H:R→(Fin l→I)→ℝ)(A B:ℝ)
    (hA:rawTopNativeRootPinBound432 r0 i0 ρ T A)(hB:rawTopNativeRootPinBound432 r0 i0 ρ H B):
    rawTopNativeRootPinBound432 r0 i0 ρ (rawTopNativeTensorConcat432 T H) (A*B):=by
  refine ⟨mul_nonneg hA.1 hB.1,fun r=>rawTopNativeTensorConcatRootCap432 r0 i0 ρ T H A B hA.1 hB.1 hA.2.1 hB.2.1 r,?_⟩
  intro s i
  refine Fin.addCases (fun j=>?_ ) (fun j=>?_) s
  · exact rawTopNativeTensorConcatPinnedLeft432 r0 i0 ρ T H A B hB.1 j i (hA.2.2 j i) hB.2.1
  · exact rawTopNativeTensorConcatPinnedRight432 r0 i0 ρ T H A B hA.1 j i hA.2.1 (hB.2.2 j i)

theorem rawTopNativeRootPinFiniteComb432{Z:Type}[Fintype Z](r0:R→X)(i0:I→X)(ρ:ℝ)
    (c:Z→ℝ)(T:Z→R→(Fin k→I)→ℝ)(B:Z→ℝ)(h:∀z,rawTopNativeRootPinBound432 r0 i0 ρ (T z) (B z)):
    rawTopNativeRootPinBound432 r0 i0 ρ (rawTopNativeTensorFiniteCombination432 c T) (∑z:Z,|c z| * B z):=
  ⟨Finset.sum_nonneg (fun z _=>mul_nonneg (abs_nonneg _) (h z).1),
    fun r=>rawTopNativeTensorFiniteCombinationRootCap432 r0 i0 ρ c T B (fun z r=>(h z).2.1 r) r,
    fun s i=>rawTopNativeTensorFiniteCombinationPinnedCap432 r0 i0 ρ c T B (fun z s i=>(h z).2.2 s i) s i⟩

theorem rawTopNativeRootPinScale432(r0:R→X)(i0:I→X)(ρ:ℝ)
    (T:R→(Fin k→I)→ℝ)(c B:ℝ)(h:rawTopNativeRootPinBound432 r0 i0 ρ T B):
    rawTopNativeRootPinBound432 r0 i0 ρ (fun r q=>c*T r q) (|c| * B):=by
  have hh:=rawTopNativeRootPinFiniteComb432 r0 i0 ρ (fun _:Unit=>c) (fun _:Unit=>T) (fun _:Unit=>B) (fun _=>h)
  have he:rawTopNativeTensorFiniteCombination432 (fun _:Unit=>c) (fun _:Unit=>T)=(fun r q=>c*T r q):=by
    funext r q
    simp [rawTopNativeTensorFiniteCombination432]
  rw [he] at hh
  simpa using hh

theorem rawTopNativeRootPinAdd432(r0:R→X)(i0:I→X)(ρ:ℝ)
    (T H:R→(Fin k→I)→ℝ)(A B:ℝ)
    (hA:rawTopNativeRootPinBound432 r0 i0 ρ T A)(hB:rawTopNativeRootPinBound432 r0 i0 ρ H B):
    rawTopNativeRootPinBound432 r0 i0 ρ (fun r q=>T r q+H r q) (A+B):=by
  have hh:=rawTopNativeRootPinFiniteComb432 r0 i0 ρ (fun _:Bool=>(1:ℝ))
    (fun z:Bool=>if z then T else H) (fun z:Bool=>if z then A else B) (fun z=>by cases z <;> simp_all)
  have he:rawTopNativeTensorFiniteCombination432 (fun _:Bool=>(1:ℝ)) (fun z:Bool=>if z then T else H)=(fun r q=>T r q+H r q):=by
    funext r q
    simp [rawTopNativeTensorFiniteCombination432,Fintype.sum_bool,add_comm]
  rw [he] at hh
  simpa [Fintype.sum_bool,add_comm] using hh

theorem rawTopNativeRootPinSum432{Z:Type}[Fintype Z](r0:R→X)(i0:I→X)(ρ:ℝ)
    (T:Z→R→(Fin k→I)→ℝ)(B:Z→ℝ)(h:∀z,rawTopNativeRootPinBound432 r0 i0 ρ (T z) (B z)):
    rawTopNativeRootPinBound432 r0 i0 ρ (fun r q=>∑z:Z,T z r q) (∑z:Z,B z):=by
  have hh:=rawTopNativeRootPinFiniteComb432 r0 i0 ρ (fun _:Z=>(1:ℝ)) T B h
  have he:rawTopNativeTensorFiniteCombination432 (fun _:Z=>(1:ℝ)) T=(fun r q=>∑z:Z,T z r q):=by
    funext r q
    simp [rawTopNativeTensorFiniteCombination432]
  rw [he] at hh
  simpa using hh

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeRootPinWeak432
#print axioms Step17Source.Occupied.Marked.rawTopNativeRootPinConcat432
#print axioms Step17Source.Occupied.Marked.rawTopNativeRootPinAdd432
#print axioms Step17Source.Occupied.Marked.rawTopNativeRootPinSum432
