import XuGap.ActualFiniteBandUltralimitMaps
noncomputable section
open Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
variable (A : ℕ → H →L[ℂ] H) (K : ℝ)
    (hK : ∀ n, ‖A n‖ ≤ K)
    (hband : ∀ L : ℝ, 0 ≤ L → ∃ M : ℝ, 0 ≤ M ∧
      ∀ n v, S.cut (e n * L) v = v → S.cut (e n * M) (A n v) = A n v)
theorem mapPoint_eventual_bound (C : ℝ) (hC : 0 ≤ C) (hlim : ∀ᶠ n in (U : Filter ℕ), ‖A n‖ ≤ C) (u : ActualUltraPreHilbert U S e he) :
    ‖mapPoint U S e he A K hK hband u‖ ≤ C * ‖u‖ := by
  let v := mapPoint U S e he A K hK hband u
  have hk := hC
  have hv := (Complex.continuous_re.tendsto _).comp (ActualBandSeq.tendsto_inner U v.seq v.seq)
  have hu := ((Complex.continuous_re.tendsto _).comp
    (ActualBandSeq.tendsto_inner U u.seq u.seq)).const_mul (C^2)
  have hh := le_of_tendsto_of_tendsto hv hu (hlim.mono (fun n hn => by
    change RCLike.re ⟪A n (u.seq.val n), A n (u.seq.val n)⟫_ℂ ≤
      C^2 * RCLike.re ⟪u.seq.val n, u.seq.val n⟫_ℂ
    rw [inner_self_eq_norm_sq,inner_self_eq_norm_sq]
    have h := (A n).le_of_opNorm_le hn (u.seq.val n)
    calc
      ‖A n (u.seq.val n)‖^2 ≤ (C*‖u.seq.val n‖)^2 :=
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hk (norm_nonneg _))).mpr h
      _ = _ := by ring))
  change RCLike.re (ActualBandSeq.limitInner U v.seq v.seq) ≤
    C^2 * RCLike.re (ActualBandSeq.limitInner U u.seq u.seq) at hh
  change RCLike.re ⟪v,v⟫_ℂ ≤ C^2 * RCLike.re ⟪u,u⟫_ℂ at hh
  rw [← norm_sq_eq_re_inner,← norm_sq_eq_re_inner] at hh
  exact (sq_le_sq₀ (norm_nonneg v) (mul_nonneg hk (norm_nonneg u))).mp (by
    calc
      ‖v‖^2 ≤ C^2*‖u‖^2 := hh
      _ = (C*‖u‖)^2 := by ring)

theorem mapHilbert_eventual_bound (C : ℝ) (hC : 0 ≤ C) (hlim : ∀ᶠ n in (U : Filter ℕ), ‖A n‖ ≤ C) (x : Hilbert U S e he) :
    ‖mapHilbert U S e he A K hK hband x‖ ≤ C * ‖x‖ := by
  induction x using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_le (mapHilbert U S e he A K hK hband).continuous.norm
      (continuous_const.mul continuous_norm)
  | ih u =>
    change ‖mapHilbert U S e he A K hK hband (embed U S e he u)‖ ≤ C * ‖(u : Hilbert U S e he)‖
    rw [mapHilbert_embed,UniformSpace.Completion.norm_coe]
    change ‖(mapPoint U S e he A K hK hband u : Hilbert U S e he)‖ ≤ _
    rw [UniformSpace.Completion.norm_coe]
    exact mapPoint_eventual_bound U S e he A K hK hband C hC hlim u


#print axioms XuGap.ActualUltraPreHilbert.mapPoint_eventual_bound
#print axioms XuGap.ActualUltraPreHilbert.mapHilbert_eventual_bound
end ActualUltraPreHilbert
end XuGap
