import XuGap.ActualFiniteBandUltralimitMaps
/- Direct pinned Lean4.19 trust-zero concatenated replay EXIT0, no warnings,
all thirteen printed declarations only allowed logic axioms. -/
noncomputable section
open Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)

variable (A : ℕ → H →L[ℂ] H) (K : ℝ)
    (hK : ∀ n, ‖A n‖ ≤ K)
    (hband : ∀ L : ℝ, 0 ≤ L → ∃ M : ℝ, 0 ≤ M ∧
      ∀ n v, S.cut (e n * L) v = v → S.cut (e n * M) (A n v) = A n v)

theorem mapHilbert_inner (u v : ActualUltraPreHilbert U S e he) :
    ⟪embed U S e he u, mapHilbert U S e he A K hK hband (embed U S e he v)⟫_ℂ =
      actualUltraLimit U (fun n => ⟪u.seq.val n, A n (v.seq.val n)⟫_ℂ) := by
  rw [mapHilbert_embed,embed_inner]
  rfl

theorem mapHilbert_ne_zero_of_witness (u v : ActualUltraPreHilbert U S e he) {c : ℝ}
    (hc : 0 < c)
    (hw : ∀ᶠ n in (U : Filter ℕ), c ≤ (⟪u.seq.val n, A n (v.seq.val n)⟫_ℂ).re) :
    mapHilbert U S e he A K hK hband ≠ 0 := by
  have hb := embed_inner_real_lower U S e he u
    (mapPoint U S e he A K hK hband v) c hw
  rw [← mapHilbert_embed] at hb
  intro hz
  rw [hz,ContinuousLinearMap.zero_apply,inner_zero_right,Complex.zero_re] at hb
  exact (not_le_of_gt hc) hb

def scaledCut (L : ℝ) (hL : 0 ≤ L) : Hilbert U S e he →L[ℂ] Hilbert U S e he :=
  mapHilbert U S e he (fun n => S.cut (e n * L)) 1
    (fun n => (S.cut_band (e n * L)).contraction)
    (fun _ _ => ⟨L,hL,fun n v _ => (S.cut_band (e n*L)).idem v⟩)

theorem scaledCut_bound (L : ℝ) (hL : 0 ≤ L) (x : Hilbert U S e he) :
    ‖scaledCut U S e he L hL x‖ ≤ ‖x‖ := by
  simpa only [scaledCut,one_mul] using
    mapHilbert_bound U S e he (fun n => S.cut (e n * L)) 1
      (fun n => (S.cut_band (e n * L)).contraction)
      (fun _ _ => ⟨L,hL,fun n v _ => (S.cut_band (e n*L)).idem v⟩) x

theorem scaledCut_fixed_embed (L : ℝ) (hL : 0 ≤ L) (u : ActualUltraPreHilbert U S e he)
    (hu : ∀ n, S.cut (e n * L) (u.seq.val n) = u.seq.val n) :
    scaledCut U S e he L hL (embed U S e he u) = embed U S e he u := by
  unfold scaledCut
  rw [mapHilbert_embed]
  congr 1
  apply (equiv U S e he).injective
  apply Subtype.ext
  funext n
  exact hu n


#print axioms XuGap.ActualUltraPreHilbert.mapHilbert_inner
#print axioms XuGap.ActualUltraPreHilbert.mapHilbert_ne_zero_of_witness
#print axioms XuGap.ActualUltraPreHilbert.scaledCut_fixed_embed
end ActualUltraPreHilbert
#print axioms XuGap.ActualUltraPreHilbert.scaledCut_bound

end XuGap
