import XuGap.ActualScaledReadTimeCore
import XuGap.ActualNativeOriginalTimeRegular
import XuGap.ActualNativeRawShift

noncomputable section
open Filter Topology Set
namespace XuGap
namespace ActualUltraPreHilbert
variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group L] [TopologicalSpace L] {S : JointSpectrum H} (X : ContinuumSector S L ι)
  (U : Ultrafilter ℕ) (e : ℕ → ℝ) (hp : ∀ n,0<e n)

def actualTimeDiffIter (f : SpaceTest) : ℕ → SpaceTest
  | 0 => f
  | r+1 => actualTimeDiffTest (actualTimeDiffIter f r)

theorem actualTimeDiffIter_compact (f:SpaceTest) (hf:HasCompactSupport (⇑f:Momentum→ℂ)) (r:ℕ) :
    HasCompactSupport (⇑(actualTimeDiffIter f r):Momentum→ℂ) := by
  induction r with
  | zero => exact hf
  | succ r hr => exact actualTimeDiffTest_compact _ hr

def actualOriginalTimeReadFamily (i:ι) (f:SpaceTest) (a:ℕ→ℂ) :
    ℕ → ℕ → Module.End ℂ S.resolution.smooth :=
  fun r => actualScaledReadF X e i (actualTimeDiffIter f r) a

def ActualRawLinearShell (S : JointSpectrum H) (U : Ultrafilter ℕ) (e:ℕ→ℝ)
    (F:ℕ→Module.End ℂ S.resolution.smooth) : Prop :=
  ∃ C:ℝ, 0≤C ∧ ∀ j k:ℕ, ∀ᶠ n in (U:Filter ℕ), ∀ v:H,
    ‖actualEnergyWindow S (e n) j (F n (actualRawWindowCore S (e n) k v))‖ ≤
      (C*(1+(j:ℝ)+k)/(1+|(j:ℝ)-k|)^3)*‖v‖

theorem actualOriginalTimeRead_family_regular
    (i:ι) (f:SpaceTest) (hf:HasCompactSupport (⇑f:Momentum→ℂ)) (a:ℕ→ℂ)
    (d:ℕ→ℕ)
    (hRaw:∀ r, ActualRawEq13 S e (actualOriginalTimeReadFamily X e i f a r) (d r))
    (hStrong:∀ r, ActualRawLinearShell S U e (actualOriginalTimeReadFamily X e i f a r))
    (hF : OriginalRowModel S e hp (actualScaledReadF X e i f a)) :
    EnergyRegular (actualN (actualJointSpectrum U S e (fun n=>(hp n).le) hp))
      ((actualRowRapid U S e hp (actualScaledReadF X e i f a) hF).linear _) := by
  let F:=actualOriginalTimeReadFamily X e i f a
  let hR (r:ℕ):=actualOriginalRowModel_fromRawEq13 S e hp (F r) (d r) (hRaw r)
  have he : EnergyRegular (actualN (actualJointSpectrum U S e (fun n=>(hp n).le) hp))
      ((actualRowRapid U S e hp (F 0) (hR 0)).linear _) := by
    apply actualNativeOriginalTimeRegular X U e hp F hR
    · intro r n
      exact actualScaledRead_time_core X i (e n) (hp n) (a n) _ (actualTimeDiffIter_compact f hf r)
    · intro r
      obtain ⟨C,hC,h⟩:=hStrong r
      refine ⟨C,hC,fun j k=>?_⟩
      filter_upwards [h j k] with n hn
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro v
      rw [actualOriginalRawWindow_native S e hp (F r) (hR r).bounds]
      exact hn v
  rw [actualNativeRow_model_irrel U S e hp (F 0) (hR 0) hF] at he
  exact he

#print axioms XuGap.ActualUltraPreHilbert.actualTimeDiffIter_compact
#print axioms XuGap.ActualUltraPreHilbert.actualOriginalTimeRead_family_regular
end ActualUltraPreHilbert
end XuGap
