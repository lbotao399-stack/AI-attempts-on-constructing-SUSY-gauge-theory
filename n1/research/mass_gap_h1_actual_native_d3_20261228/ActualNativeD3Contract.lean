import XuGap.ActualNativeChargeTranslation
import XuGap.ActualNativeGradedAlgebra
noncomputable section
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (U:Ultrafilter ℕ) (e:ℕ→ℝ) (hp:∀ n,0<e n)
theorem actualNativeD3_contract :
    let T:=actualJointSpectrum U S e (fun n=>(hp n).le) hp
    let G:=actualNativeSuperalgebra X e hp U
    let g:=actualNativeGrading X e hp U
    WardCore G g ∧
      (∀ j,IsTranslationGenerator T j (G.P j)) ∧
      (∀ z,Commute g.sign (T.U z)) ∧
      (∀ i z (x:T.resolution.smooth),G.Q i (T.translate z x)=T.translate z (G.Q i x)) ∧
      (∀ i z (x:T.resolution.smooth),G.bar i (T.translate z x)=T.translate z (G.bar i x)) ∧
      (∀ i E,0≤E→∀ x:T.resolution.smooth,T.cut E x=(x:Hilbert U S e (fun n=>(hp n).le))→
        ‖G.Q i x‖≤2*Real.sqrt E*‖x‖ ∧ ‖G.bar i x‖≤2*Real.sqrt E*‖x‖) := by
  dsimp only
  refine ⟨actualNativeWardCore X e hp U,actualNativeSuperalgebra_generators X e hp U,
    actualNativeGrade_translation_global U S e hp X,?_,?_,?_⟩
  · intro i z x
    apply Subtype.ext
    exact actualNativeQ_translation U S e hp X false i z x
  · intro i z x
    apply Subtype.ext
    exact actualNativeQ_translation U S e hp X true i z x
  · intro i E hE x hx
    let G:=actualNativeSuperalgebra X e hp U
    exact G.charge_bound x i hE ((actualNativeSuperalgebra_generators X e hp U 0).cutoff.low E hE x hx)
#print axioms XuGap.ActualUltraPreHilbert.actualNativeD3_contract
end ActualUltraPreHilbert
end XuGap
