import XuGap.ActualFiniteBandUltralimit
/- Direct trust-zero replay concatenated with the previous module: EXIT0,
no warnings, all ten printed declarations only allowed logic axioms.
This file keeps the operator extension separate from the frozen Hilbert constructor. -/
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

def mapPoint (u : ActualUltraPreHilbert U S e he) : ActualUltraPreHilbert U S e he :=
  ⟨⟨fun n => A n (u.seq.val n), by
    obtain ⟨L,C,hL,hu,hC⟩ := u.seq.property
    obtain ⟨M,hM,h⟩ := hband L hL
    have hk : 0 ≤ K := (norm_nonneg (A 0)).trans (hK 0)
    exact ⟨M,K*C,hM,fun n => h n _ (hu n),fun n =>
      ((A n).le_of_opNorm_le (hK n) _).trans (mul_le_mul_of_nonneg_left (hC n) hk)⟩⟩⟩

def mapLinear : ActualUltraPreHilbert U S e he →ₗ[ℂ] ActualUltraPreHilbert U S e he where
  toFun := mapPoint U S e he A K hK hband
  map_add' u v := by
    apply (equiv U S e he).injective
    apply Subtype.ext
    funext n
    exact map_add (A n) _ _
  map_smul' c u := by
    apply (equiv U S e he).injective
    apply Subtype.ext
    funext n
    exact map_smul (A n) _ _

theorem mapPoint_bound (u : ActualUltraPreHilbert U S e he) :
    ‖mapPoint U S e he A K hK hband u‖ ≤ K * ‖u‖ := by
  let v := mapPoint U S e he A K hK hband u
  have hk : 0 ≤ K := (norm_nonneg (A 0)).trans (hK 0)
  have hv := (Complex.continuous_re.tendsto _).comp (ActualBandSeq.tendsto_inner U v.seq v.seq)
  have hu := ((Complex.continuous_re.tendsto _).comp
    (ActualBandSeq.tendsto_inner U u.seq u.seq)).const_mul (K^2)
  have hh := le_of_tendsto_of_tendsto' hv hu (fun n => by
    change RCLike.re ⟪A n (u.seq.val n), A n (u.seq.val n)⟫_ℂ ≤
      K^2 * RCLike.re ⟪u.seq.val n, u.seq.val n⟫_ℂ
    rw [inner_self_eq_norm_sq,inner_self_eq_norm_sq]
    have h := (A n).le_of_opNorm_le (hK n) (u.seq.val n)
    calc
      ‖A n (u.seq.val n)‖^2 ≤ (K*‖u.seq.val n‖)^2 :=
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hk (norm_nonneg _))).mpr h
      _ = _ := by ring)
  change RCLike.re (ActualBandSeq.limitInner U v.seq v.seq) ≤
    K^2 * RCLike.re (ActualBandSeq.limitInner U u.seq u.seq) at hh
  change RCLike.re ⟪v,v⟫_ℂ ≤ K^2 * RCLike.re ⟪u,u⟫_ℂ at hh
  rw [← norm_sq_eq_re_inner,← norm_sq_eq_re_inner] at hh
  exact (sq_le_sq₀ (norm_nonneg v) (mul_nonneg hk (norm_nonneg u))).mp (by
    calc
      ‖v‖^2 ≤ K^2*‖u‖^2 := hh
      _ = (K*‖u‖)^2 := by ring)

def mapCLM : ActualUltraPreHilbert U S e he →L[ℂ] ActualUltraPreHilbert U S e he :=
  (mapLinear U S e he A K hK hband).mkContinuous K (mapPoint_bound U S e he A K hK hband)

def completionCLM (F : ActualUltraPreHilbert U S e he →L[ℂ] ActualUltraPreHilbert U S e he) :
    Hilbert U S e he →L[ℂ] Hilbert U S e he where
  toLinearMap := {
    toFun := UniformSpace.Completion.map F
    map_add' x y := by
      induction x,y using UniformSpace.Completion.induction_on₂ with
      | hp =>
        exact isClosed_eq (UniformSpace.Completion.continuous_map.comp
          (continuous_fst.add continuous_snd))
          ((UniformSpace.Completion.continuous_map.comp continuous_fst).add
            (UniformSpace.Completion.continuous_map.comp continuous_snd))
      | ih x y =>
        rw [← UniformSpace.Completion.coe_add,
          UniformSpace.Completion.map_coe F.uniformContinuous,
          UniformSpace.Completion.map_coe F.uniformContinuous,
          UniformSpace.Completion.map_coe F.uniformContinuous,map_add,
          UniformSpace.Completion.coe_add]
    map_smul' c x := by
      induction x using UniformSpace.Completion.induction_on with
      | hp =>
        exact isClosed_eq (UniformSpace.Completion.continuous_map.comp (continuous_id.const_smul c))
          (UniformSpace.Completion.continuous_map.const_smul c)
      | ih x =>
        rw [← UniformSpace.Completion.coe_smul,UniformSpace.Completion.map_coe F.uniformContinuous,
          UniformSpace.Completion.map_coe F.uniformContinuous,map_smul,
          UniformSpace.Completion.coe_smul]
        rfl }
  cont := UniformSpace.Completion.continuous_map

def mapHilbert : Hilbert U S e he →L[ℂ] Hilbert U S e he :=
  completionCLM U S e he (mapCLM U S e he A K hK hband)

theorem mapHilbert_embed (u : ActualUltraPreHilbert U S e he) :
    mapHilbert U S e he A K hK hband (embed U S e he u) =
      embed U S e he (mapPoint U S e he A K hK hband u) :=
  UniformSpace.Completion.map_coe (mapCLM U S e he A K hK hband).uniformContinuous u

theorem mapHilbert_bound (x : Hilbert U S e he) :
    ‖mapHilbert U S e he A K hK hband x‖ ≤ K * ‖x‖ := by
  induction x using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_le (mapHilbert U S e he A K hK hband).continuous.norm
      (continuous_const.mul continuous_norm)
  | ih u =>
    change ‖mapHilbert U S e he A K hK hband (embed U S e he u)‖ ≤ K * ‖(u : Hilbert U S e he)‖
    rw [mapHilbert_embed,UniformSpace.Completion.norm_coe]
    change ‖(mapPoint U S e he A K hK hband u : Hilbert U S e he)‖ ≤ _
    rw [UniformSpace.Completion.norm_coe]
    exact mapPoint_bound U S e he A K hK hband u


#print axioms XuGap.ActualUltraPreHilbert.mapCLM
#print axioms XuGap.ActualUltraPreHilbert.mapHilbert_embed
#print axioms XuGap.ActualUltraPreHilbert.mapHilbert_bound
end ActualUltraPreHilbert
#print axioms XuGap.ActualUltraPreHilbert.mapPoint_bound

end XuGap
