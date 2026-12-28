import XuGap.ActualNativePhysicalPointDecayFromShell

noncomputable section
open Filter Topology
namespace XuGap
namespace ActualUltraPreHilbert
variable {H ι L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X : ContinuumSector S L ι)
  (i:ι) (w:WardLocality X.fields) (a:ℝ) (ha:0≤a) (p:ℕ) (hp:a≤p)
variable {C K:ℝ} (hC:0≤C) (hK:0≤K)
  (hF:∀ E:ℝ,0<E→E≤1/8→‖physicalPoint (X.fields.form i) E 0‖≤C*E^a)
  (hG:∀ E:ℝ,0<E→E≤1/8→‖physicalPoint (X.fields.form (X.fields.conjugate i)) E 0‖≤K*E^a)
  (hStrict:Tendsto (fun E:ℝ=>‖physicalPoint (X.fields.form (X.fields.conjugate i)) E 0 X.fields.vacuum‖/E^a)
      (𝓝[>] 0) (𝓝 0))
  (f₀:ShortSeed (1/16))

include w ha hp hC hK hF hG hStrict f₀ in
theorem actualNativePhysicalPoint_decayFromAllShells
    (hStrong : ∀ (e:ℕ→ℝ), (∀ n,0<e n) → (∀ n,e n≤1) → Tendsto e atTop (𝓝 0) →
      ∀ U:Ultrafilter ℕ, (U:Filter ℕ)≤atTop →
      ∀ (f:SpaceTest) (η:ℝ),0<η→η≤1→NativeSchwartz.LocalTest η f →
      ∀ r:ℕ,
      ActualRawLinearShell S U e (actualOriginalTimeReadFamily X e i f (fun n=>↑((e n)^(-a))) r) ∧
      ActualRawLinearShell S U e (actualOriginalTimeReadFamily X e (X.fields.conjugate i)
        (actualConjugateSpaceTest f) (fun n=>↑((e n)^(-a))) r)) :
    Tendsto (fun E:ℝ=>‖physicalPoint (X.fields.form i) E 0‖/E^a) (𝓝[>] 0) (𝓝 0) := by
  have h:=actualSequentialUltrafilter_small
    (fun E:ℝ=>‖(↑(E^(-a)):ℂ) • physicalPoint (X.fields.form i) E 0‖)
    (fun e he he1 he0 U hU=>
      actualNativePhysicalPoint_decayFromShell X U hU e he he1 he0 i w a ha p hp hC hK hF hG hStrict
        f₀ (hStrong e he he1 he0 U hU))
  refine h.congr' ?_
  filter_upwards [show ∀ᶠ E:ℝ in 𝓝[>] (0:ℝ),0<E from self_mem_nhdsWithin] with E hE
  have hnorm : ‖(↑(E^(-a)):ℂ) • physicalPoint (X.fields.form i) E 0‖ =
      ‖(↑(E^(-a)):ℂ)‖ * ‖physicalPoint (X.fields.form i) E 0‖ := norm_smul (↑(E^(-a)):ℂ) (physicalPoint (X.fields.form i) E 0)
  rw [hnorm,Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg hE.le _),
      Real.rpow_neg hE.le,div_eq_mul_inv,mul_comm]

#print axioms XuGap.ActualUltraPreHilbert.actualNativePhysicalPoint_decayFromAllShells
end ActualUltraPreHilbert
end XuGap
