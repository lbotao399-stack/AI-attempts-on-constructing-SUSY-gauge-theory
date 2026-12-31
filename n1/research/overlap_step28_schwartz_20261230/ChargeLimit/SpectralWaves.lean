import ChargeLimit.ReflectionRead

/-! Cutoff approximation in the converse direction, for the seminorm
estimate alone. This argument does not require field identities. -/
noncomputable section
open Paper Filter SchwartzKernel MeasureTheory FourierTransform
open scoped Topology FourierTransform
namespace ChargeLimit.Reflection
open Physical Ordered Tubes Reconstruction
variable {D : Data} {k : ℕ} {l : Fin k → Paper.Field} {f : Fin k → Test}

lemma finite_wave (hd : Envelope D) (l : Fin k → Paper.Field)
    (hf : ∀ j, HasCompactSupport (⇑(f j))) (n : ℕ) :
    D.moment (cutWord l hf n) =
      ∫ x, packet f x * cutoffPairing (D.momentum l) (node_pos n) x := by
  let u := fun j => integralWave (node_pos n) (hf j)
  have hu : productTest (fun j => 𝓕 (u j)) = 𝓕 (productTest u) := by
    ext1 x
    rw [product_apply,fourier_product]
  unfold cutWord waveTest
  rw [(envelope_iff.mp hd l).moment,hu,fourierInv_fourier_eq]
  have hc := compact_packetWave (node_pos n) hf
  have he := integral_clm _ hc.cont _ (packetWave_integral (node_pos n) hf)
    (hc.bound (μ:=volume)) (D.momentum l)
  simp only [map_smul,smul_eq_mul] at he
  exact he.symm

theorem wave_limit (hd : Envelope D) (l : Fin k → Paper.Field)
    (hf : ∀ j, HasCompactSupport (⇑(f j))) (ho : TimeOrdered (packetTest f)) :
    Tendsto (fun n => D.moment (cutWord l hf n)) atTop
      (𝓝 (D.get l (packetTest f) / factor l)) := by
  have h := envelope_iff.mp hd l
  have hr := h.cuts
  rw [← project_packet hd.regular l ho]
  have hj : (∫ x, packet f x * D.extension l (Paper.euclidean x)) =
      ∫ x, packetTest f x * continuation (D.momentum l) (Paper.euclidean x) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    by_cases hx : x ∈ tsupport (packetTest f)
    · rw [h.provides.eq ((chamber_iff x).mp (ho.2 hx))]
      rfl
    have he : packet f x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [he,image_eq_zero_of_notMem_tsupport hx]
  rw [hj]
  refine (hr.remove_cutoff (capProduct_zero k) ho).congr ?_
  intro n
  rw [finite_wave hd l hf]
  apply integral_congr_ae
  filter_upwards with x
  change packet f x * _ = _
  by_cases hx : x ∈ tsupport (packetTest f)
  · rw [hr.pairing_eq _ (ho.2 hx)]
  have he : packet f x = 0 := image_eq_zero_of_notMem_tsupport hx
  rw [he,zero_mul,zero_mul]

end ChargeLimit.Reflection
