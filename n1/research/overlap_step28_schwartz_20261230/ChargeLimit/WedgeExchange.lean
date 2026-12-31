import ChargeLimit.TiedIntegral

/-! The two rotations through opposite angles give the same value
at the partially closed gap, up to the exchange sign. The remaining
edge limit now yields a statement about real vacuum words. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology
namespace ChargeLimit.Rotation
open Ordered Reconstruction Tubes
variable {k : ℕ} {i j : Fin k} {D : Data} {f : Fin k → Test}

lemma Angular.partial_exchange (h : Angular D) (hd : Envelope D) (hij : i.val+1 = j.val)
    (hc : ∀ a, HasCompactSupport (⇑(f a))) (hw : ∀ x ∈ tsupport (packet f), InWedge i j x)
    (l : Fin k → Paper.Field) {t : ℝ} (ht : 0 < t) :
    partialMoment D l f j t = phase (l i) (l j) *
      partialMoment D (l ∘ Equiv.swap i j) (f ∘ Equiv.swap i j) j t := by
  have hn : Tendsto (fun θ : ℝ => -θ) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_neg.continuousWithinAt (x:=(0:ℝ)) (s:=Set.Ioi 0)).tendsto
  have ha := small_windows hij ht (packet_compact hc) hw
  have hb := (h.fixed l).filter_mono (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  have he := hn.eventually (h.fixed (l ∘ Equiv.swap i j))
  obtain ⟨θ,hθ,h0,h1,h2⟩ := ((h.crossed l i j hij).and_eventually
    (ha.and (hb.and he))).exists
  have hl := angle_value hd h1 hc j ht.le (Equiv.refl _) (fun x hx => (h0 x hx).1)
  have hr := angle_value hd h2 hc j ht.le (Equiv.swap i j) (fun x hx => (h0 x hx).2)
  change partialMoment D l f j t =
    ∫ x : Points k, packet f x * along D l θ id (tied j t 0 x) at hl
  rw [hl,hr,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  by_cases hx : x ∈ tsupport (packet f)
  · have hp : tied j t 0 x ∈ window (-θ) (Equiv.swap i j) := by
      change Wedge.move _ (tied j t 0 x ∘ Equiv.swap i j) ∈ tube k
      rw [tied_swap hij]
      exact (h0 x hx).2
    rw [hθ.extend hd.regular (h0 x hx).1 hp,along,along,tied_swap hij,Function.comp_id]
    ring
  simp [image_eq_zero_of_notMem_tsupport hx]

theorem Angular.wedge (h : Angular D) (hd : Envelope D) (hij : i.val+1 = j.val)
    (hc : ∀ a, HasCompactSupport (⇑(f a))) (hw : ∀ x ∈ tsupport (packet f), InWedge i j x)
    (l : Fin k → Paper.Field) :
    D.moment (tuple l f) = phase (l i) (l j) *
      D.moment (tuple (l ∘ Equiv.swap i j) (f ∘ Equiv.swap i j)) := by
  refine tendsto_nhds_unique_of_eventuallyEq (close_rest hd l f j)
    ((close_rest hd _ _ j).const_mul _) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact h.partial_exchange hd hij hc hw l ht

end ChargeLimit.Rotation
