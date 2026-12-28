import XuGap.ActualOriginalEffectShape
import XuGap.ActualOriginalPointZero
import XuGap.ActualNativePointWitness
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace SchwartzMap
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
    (hp : ∀ i, 0 < e i)
-- One actual original field/adjoint pair and its already established native window and column bounds.
structure OriginalLocalPair where
  F : ℕ → Module.End ℂ S.resolution.smooth
  G : ℕ → Module.End ℂ S.resolution.smooth
  formal : ∀ (i : ℕ) (x y : S.resolution.smooth), ⟪(F i x:H),(y:H)⟫_ℂ = ⟪(x:H),(G i y:H)⟫_ℂ
  hF : ∀ l m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i v, ‖originalNativeFieldBlock S e F l m i v‖ ≤ C*‖v‖
  hFt : ∀ (m : ℕ) (δ : ℝ), 0 < δ → ∃ N : ℕ, ∀ n k, N ≤ n → N ≤ k →
      ∀ i v, ‖originalNativeFieldBlock S e F n m i v-originalNativeFieldBlock S e F k m i v‖ ≤ δ*‖v‖
  hG : ∀ l m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i v, ‖originalNativeFieldBlock S e G l m i v‖ ≤ C*‖v‖
  hGt : ∀ (m : ℕ) (δ : ℝ), 0 < δ → ∃ N : ℕ, ∀ n k, N ≤ n → N ≤ k →
      ∀ i v, ‖originalNativeFieldBlock S e G n m i v-originalNativeFieldBlock S e G k m i v‖ ≤ δ*‖v‖
  p : ℕ
  q : ℕ
  hB : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j k i,
      ‖nativeWindowData S e (actualOriginalNativeBlocks S e he F hF hFt) j k i‖ ≤ C*(1+(j:ℝ)+k)^p/(1+|(j:ℝ)-k|)^N
  hD : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j k i,
      ‖nativeWindowData S e (actualOriginalNativeBlocks S e he G hG hGt) j k i‖ ≤ C*(1+(j:ℝ)+k)^q/(1+|(j:ℝ)-k|)^N
  C : ℝ
  K : ℝ
  C0 : 0 ≤ C
  K0 : 0 ≤ K
  hC : ∀ i v, ‖originalUncutColumn S e G 2 i v‖ ≤ C*‖v‖
  htail : ∀ (n i:ℕ), ‖originalBoundedColumn S e G 2 C hC i-
      S.cut (e i*n)*originalBoundedColumn S e G 2 C hC i‖ ≤ K/(1+(n:ℝ))

variable (L : OriginalLocalPair S e he)
def OriginalLocalPair.act : Module.End ℂ (actualJointSpectrum U S e he hp).resolution.smooth :=
  nativeFieldAct U S e he hp (actualOriginalNativeBlocks S e he L.F L.hF L.hFt) L.p L.hB
def OriginalLocalPair.back : Module.End ℂ (actualJointSpectrum U S e he hp).resolution.smooth :=
  nativeFieldAct U S e he hp (actualOriginalNativeBlocks S e he L.G L.hG L.hGt) L.q L.hD
def OriginalLocalPair.adjoint :
    ∀ x y : (actualJointSpectrum U S e he hp).resolution.smooth,
      ⟪(L.act U S e he hp x:Hilbert U S e he),(y:Hilbert U S e he)⟫_ℂ =
      ⟪(x:Hilbert U S e he),(L.back U S e he hp y:Hilbert U S e he)⟫_ℂ :=
  nativeRapid_formal U S e he hp _ _ L.p L.q L.hB L.hD (originalNativeBlock_formal S e L.F L.G L.formal)

def OriginalLocalPair.graph : FieldGraph (Hilbert U S e he) :=
  actualOriginalEffectGraph U S e he hp L.F L.G L.formal L.hF L.hFt L.hG L.hGt L.p L.q L.hB L.hD

omit [CompleteSpace H] in
theorem OriginalLocalPair.graph_eq :
    L.graph U S e he hp =
      actualFieldGraph (actualJointSpectrum U S e he hp).resolution.smooth (L.act U S e he hp)
        (L.back U S e he hp) (actualJointSpectrum U S e he hp).resolution.dense (L.adjoint U S e he hp) := rfl

def OriginalLocalPair.sourceAverage (h : Momentum → ℝ) (r : ℝ) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ τ : ℝ, 0 < τ → ∀ u : ActualUltraPreHilbert U S e he,
      (∀ i, S.cut (e i*(2:ℕ)) (u.seq.val i)=u.seq.val i) →
      ∀ᶠ i in (U : Filter ℕ),
      (∫ z, ‖originalUncutColumn S e L.G 2 i (S.U ((e i)⁻¹ • (-z)) (u.seq.val i))‖^2
        ∂actualProfileMeasure h τ r) ≤ (c*Real.sqrt τ)*‖u.seq.val i‖^2

theorem OriginalLocalPair.broadAverage (h : Momentum → ℝ) (hp' : ∀ x, 0 ≤ h x)
    (hc : Continuous h) (hi : Integrable h) (hm : (∫ x,h x)=1) (r t : ℝ) (ht : 0 < t)
    (hSource : L.sourceAverage U S e he h r) :
    let T := actualJointSpectrum U S e he hp
    ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 0 < τ → ∀ v : Hilbert U S e he, T.cut 1 v=v →
      (∫ x,actualBroadWeight h n x*(actualSpatialMatrix T ((L.graph U S e he hp).effect t) v
        (splitPosition (r • shellShift τ x))).re) ≤ C*Real.sqrt τ*‖v‖^2 := by
  obtain ⟨c,hc0,hOriginal⟩ := hSource
  simpa [OriginalLocalPair.graph] using actualOriginal_effectBroadEq15 U S e he hp L.F L.G L.formal L.hF L.hFt L.hG L.hGt L.p L.q L.hB L.hD
    1 L.C L.K c L.C0 L.K0 hc0 L.hC L.htail h hp' hc hi hm r t ht hOriginal

#print axioms XuGap.ActualUltraPreHilbert.OriginalLocalPair.act
#print axioms XuGap.ActualUltraPreHilbert.OriginalLocalPair.back
#print axioms XuGap.ActualUltraPreHilbert.OriginalLocalPair.adjoint
#print axioms XuGap.ActualUltraPreHilbert.OriginalLocalPair.graph
#print axioms XuGap.ActualUltraPreHilbert.OriginalLocalPair.graph_eq
#print axioms XuGap.ActualUltraPreHilbert.OriginalLocalPair.broadAverage
end ActualUltraPreHilbert
end XuGap
