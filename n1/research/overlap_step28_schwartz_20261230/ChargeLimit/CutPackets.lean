import ChargeLimit.CutWaves
import ChargeLimit.SpectralMultiplier

/-! Finite-cutoff tensor packets. The integration over all coordinates
is computed before removing the cutoff. This justifies the exchange
with the distribution without bounds on the unsmeared fields. -/
noncomputable section
open Paper Filter MeasureTheory Complex SchwartzKernel FourierTransform
open scoped ContDiff SchwartzMap FourierTransform
namespace ChargeLimit.Tubes
open Physical Ordered
variable {k : ℕ} {s : ℝ} (hs : 0 < s)

def capProduct (k : ℕ) := productTest (k:=k) fun _ => cap

lemma capProduct_zero (k : ℕ) : capProduct k 0 = 1 := by
  simp [capProduct,product_apply,cap_zero]

lemma capProduct_compact (k : ℕ) : HasCompactSupport (⇑(capProduct k)) :=
  (packet_compact (k:=k) (h:=fun _ => cap) (fun _ => cap_compact)).comp_homeomorph
    (ee X k).toHomeomorph

def packetWave (hs : 0 < s) (x : Points k) := productTest fun j => cutWave hs (x j)

lemma packetWave_apply (x : Points k) (ξ : Bundle k) :
    packetWave hs x ξ = capProduct k (s • ξ) * exp (exponent k (Paper.euclidean x) ξ) := by
  simp only [packetWave,product_apply,cutWave_apply,Finset.prod_mul_distrib,capProduct,
    PiLp.smul_apply,exponent_euclidean,Complex.exp_sum]

lemma continuous_packetWave : Continuous (packetWave (k:=k) hs) := by
  let Γ (a : Points k × Bundle k) := ∏ j, cap (s • a.2 j) * exp (singlePhase (a.1 j) (a.2 j))
  have hd : ContDiff ℝ ∞ Γ := by
    apply contDiff_prod
    intro j _
    let L : Points k →L[ℝ] X := ContinuousLinearMap.proj j
    let M := L.comp (ee X k).toContinuousLinearMap
    have hc : ContDiff ℝ ∞ (fun a : Points k × Bundle k => (L a.1,M a.2)) :=
      (L.contDiff.comp contDiff_fst).prodMk (M.contDiff.comp contDiff_snd)
    have he := (smooth_cut s).comp hc
    exact he
  have hc : HasCompactSupport (fun ξ : Bundle k => capProduct k (s • ξ)) :=
    (capProduct_compact k).comp_homeomorph (Homeomorph.smulOfNeZero s hs.ne')
  apply continuous_family Γ hd _ (fun _ _ => rfl)
  intro _
  refine ⟨_,hc.isCompact,Eventually.of_forall fun x ξ hξ => ?_⟩
  have he := image_eq_zero_of_notMem_tsupport hξ
  change capProduct k (s • ξ) = 0 at he
  rw [packetWave_apply,he,zero_mul]

variable {f : Fin k → Test} (hf : ∀ j, HasCompactSupport (⇑(f j)))

include hf in
lemma compact_packetWave : CompactTests (fun x => packet f x • packetWave hs x) :=
  ⟨(packet_smooth _).continuous.smul (continuous_packetWave hs),
    (packet_compact hf).smul_right⟩

include hf in
lemma packetWave_integral (ξ : Bundle k) :
    productTest (fun j => integralWave hs (hf j)) ξ =
      ∫ x, (packet f x • packetWave hs x) ξ := by
  rw [product_apply]
  simp only [integralWave_apply,smul_apply,smul_eq_mul,packet,packetWave,product_apply,
    cutWave_apply,← Finset.prod_mul_distrib]
  exact (integral_fintype_prod_volume_eq_prod (ι:=Fin k)
    (fun j x => f j x * (cap (s • ξ j) * exp (singlePhase x (ξ j))))).symm

def cutoffPairing (F : Functional k) (hs : 0 < s) (x : Points k) := F (packetWave hs x)

variable {T : QuantumTheory} {W : SectorBase T} {l : Fin k → Paper.Field} {Φ : Functional k}

theorem Represents.cutoff (h : Represents W l Φ) :
    vacuumNumber (kinBase W) (tuple l (fun j => 𝓕 (integralWave hs (hf j)))) =
      ∫ x, packet f x * cutoffPairing (frequency Φ) hs x := by
  rw [← h _ _ (fourier_product _)]
  have hc := (compact_packetWave hs hf)
  have he := integral_clm _ hc.cont _ (packetWave_integral hs hf) (hc.bound (μ:=volume))
    (frequency Φ)
  simp only [map_smul,smul_eq_mul] at he
  exact he.symm

end ChargeLimit.Tubes
