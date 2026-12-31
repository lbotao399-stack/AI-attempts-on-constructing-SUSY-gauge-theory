import ChargeLimit.CutPackets
import ChargeLimit.RemoveCutoff
import ChargeLimit.MomentAxioms

/-! Ordered Euclidean readings as limits of *ordinary* field
moments. The same frequency cutoff is used across all arities,
sectors, and smearing functions. -/
noncomputable section
open Paper MeasureTheory Filter FourierTransform
open scoped Topology FourierTransform SchwartzMap
namespace ChargeLimit.Tubes
open Physical Ordered GNS
variable {k : ℕ} {f : Fin k → Test} {F : Functional k} {s : ℝ}

lemma Restricted.pairing_eq (h : Restricted F) (hs : 0 < s)
    {x : Points k} (hx : x ∈ chamber k) :
    cutoffPairing F hs x = regularized F (capProduct k) s (Paper.euclidean x) := by
  symm
  exact h.regularized_value _ s ((chamber_iff _).mp hx)
    (fun _ _ => Eventually.of_forall fun p => packetWave_apply hs x p)

def waveTest (n : ℕ) {a : Test} (ha : HasCompactSupport (⇑a)) : Test :=
  𝓕 (integralWave (node_pos n) ha)

def cutWord (l : Fin k → Paper.Field) (hf : ∀ j, HasCompactSupport (⇑(f j))) (n : ℕ) :=
  tuple l (fun j => waveTest n (hf j))

variable {T : QuantumTheory} {W : SectorBase T} {l : Fin k → Paper.Field}
    {Φ : Functional k} {D : Data}

theorem Represents.smearing (h : Represents W l Φ) (hs : SpectrumCondition T)
    (hf : ∀ j, HasCompactSupport (⇑(f j))) (ho : TimeOrdered (packetTest f)) :
    Tendsto (fun n => vacuumNumber (kinBase W) (cutWord l hf n)) atTop
      (𝓝 (∫ x, packet f x * continuation (frequency Φ) (Paper.euclidean x))) := by
  have hr := h.restricted hs
  refine (hr.remove_cutoff (capProduct_zero k) ho).congr ?_
  intro n
  unfold cutWord waveTest
  rw [h.cutoff (node_pos n) hf]
  apply integral_congr_ae
  filter_upwards with x
  change packet f x * _ = _
  by_cases hx : x ∈ tsupport (packetTest f)
  · rw [hr.pairing_eq _ (ho.2 hx)]
  have he : packet f x = 0 := image_eq_zero_of_notMem_tsupport hx
  rw [he,zero_mul,zero_mul]

theorem ordered_limit (p : WightmanData D) (hl : factor l = 1)
    (hf : ∀ j, HasCompactSupport (⇑(f j))) (ho : TimeOrdered (packetTest f)) :
    Tendsto (fun n => D.moment (cutWord l hf n)) atTop (𝓝 (D.get l (packetTest f))) := by
  rw [euclidean_agrees p _ _ _ ho]
  let W := p.wightman p.energy
  rw [← p.number (kinBase (base W))]
  change Tendsto _ _ (𝓝 (project l
    (continuation (frequency (distribution (vacuumNumber (kinBase (base W))) l))) (packetTest f)))
  simp only [project,hl,mul_one]
  exact (represents_distribution (base W) l).smearing W.spectrum hf ho

end ChargeLimit.Tubes
