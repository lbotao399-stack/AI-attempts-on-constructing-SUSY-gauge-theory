import XuGap.ActualOriginalLocalPair
import XuGap.ActualNativePointWitness
import XuGap.ActualOriginalPointZero
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace SchwartzMap
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
    (hp : ∀ i, 0 < e i)
variable (G : Superalgebra (actualJointSpectrum U S e he hp).resolution.smooth) (grade : Grading (actualJointSpectrum U S e he hp).resolution.smooth)
variable (p : EnergyCut (G.P 0) (actualJointSpectrum U S e he hp).cut) {K : ℝ}
variable (B : NativeCutBlocks S e) (d : ℕ)
    (hB : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j k i,
      ‖nativeWindowData S e B j k i‖ ≤ C*(1+(j:ℝ)+k)^d/(1+|(j:ℝ)-k|)^N)
theorem actualNativePoint_contradiction (w : WardCore G grade) (hk : 0 ≤ K) (f : ShortSeed (1/16))
    (h : Momentum → ℝ) (hp' : ∀ x, 0 ≤ h x) (hc : Continuous h) (hi : Integrable h)
    (h0 : 0 < h 0) (hm : (∫ x,h x)=1)
    (u v : ActualUltraPreHilbert U S e he) (c : ℝ) (hc' : 0 < c)
    (hw : ∀ᶠ i in (U : Filter ℕ), c ≤ (⟪u.seq.val i,B.data 1 1 i (v.seq.val i)⟫_ℂ).re)
    (hApprox : ∀ x : (actualJointSpectrum U S e he hp).resolution.smooth, (actualJointSpectrum U S e he hp).cut 1 x=(x:Hilbert U S e he) →
      ∀ η ε : ℝ, 0 < η → η ≤ 1 → 0 < ε →
      ∃ L : OriginalLocalPair S e he,
        ‖(nativeFieldAct U S e he hp B d hB x:Hilbert U S e he)-L.act U S e he hp x‖≤ε ∧
        L.sourceAverage U S e he h η ∧
        ∀ t : ℝ, 0 < t → ∃ A : LocalReading G grade η K,
          A.op=(actualJointSpectrum U S e he hp).average η ((L.graph U S e he hp).effect t) f.f ∧
          ∃ (he0 : 0 < (1:ℝ)) (hr : 0 < η),
            Nonempty (MeasurementOrbit grade p he0 hr 24 K ((actualJointSpectrum U S e he hp).moving A.op 1 η))) :
    False := by
  obtain ⟨x,hx,hn⟩ := nativeField_point_witness U S e he hp B d hB u v c hc' hw
  let X := nativeFieldAct U S e he hp B d hB
  apply hn
  apply actualOriginalPoint_zero (actualJointSpectrum U S e he hp) G grade w p hk f h hp' hc hi h0 x
    ((actualJointSpectrum U S e he hp).cut 1 (X x)) ‖X x‖ (norm_nonneg _)
  intro η ε hη hη' hε
  obtain ⟨L,herr,hSource,hLocal⟩ := hApprox x hx η ε hη hη' hε
  refine ⟨L.act U S e he hp,L.back U S e he hp,L.adjoint U S e he hp,?_,?_,?_⟩
  · rw [← map_sub]
    exact (((actualJointSpectrum U S e he hp).cut 1).le_of_opNorm_le (((actualJointSpectrum U S e he hp).cut_band 1).contraction) _).trans (by
      rw [one_mul]; exact herr)
  · change ‖(L.act U S e he hp x:Hilbert U S e he)‖≤‖X x‖+ε
    calc
      ‖(L.act U S e he hp x:Hilbert U S e he)‖ ≤ ‖X x‖+‖(X x:Hilbert U S e he)-L.act U S e he hp x‖ := by
        rw [norm_sub_rev]
        calc
          _ = ‖(X x:Hilbert U S e he)+((L.act U S e he hp x:Hilbert U S e he)-X x)‖ := by rw [add_sub_cancel]
          _ ≤ _ := norm_add_le _ _
      _ ≤ _ := add_le_add_left herr _
  · intro t ht
    change (∃ A : LocalReading G grade η K, A.op=(actualJointSpectrum U S e he hp).average η
      ((actualFieldGraph (actualJointSpectrum U S e he hp).resolution.smooth (L.act U S e he hp) (L.back U S e he hp)
        (actualJointSpectrum U S e he hp).resolution.dense (L.adjoint U S e he hp)).effect t) f.f ∧ _) ∧ _
    rw [← L.graph_eq U S e he hp]
    exact ⟨hLocal t ht,L.broadAverage U S e he hp h hp' hc hi hm η t ht hSource⟩
#print axioms XuGap.ActualUltraPreHilbert.actualNativePoint_contradiction
end ActualUltraPreHilbert
end XuGap
