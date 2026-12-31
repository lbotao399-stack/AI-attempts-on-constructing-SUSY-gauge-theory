import ChargeLimit.ChamberFatou
import ChargeLimit.ChamberData

/-! Countable characterization of integrability of chamber observables.
In particular, no assumption of joint measurability in all test functions
and all sectors enters the mean-continuity argument. -/
noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace ChargeLimit.Ordered
variable {k n : ℕ} {S : Type} [MeasurableSpace S] {P : Measure S}
  {a : S → localTests k n → ℂ}

def OnSamples (P : Measure S) (a : S → localTests k n → ℂ) : Prop :=
  ∃ (J : Jets) (M : ℕ), ∀ i, Integrable (fun s => a s (sampleAt k n i)) P ∧
    (∫ s, ‖a s (sampleAt k n i)‖ ∂P) ≤ bill J M (sampleAt k n i)

def LocalFamily (P : Measure S) (a : S → localTests k n → ℂ) : Prop :=
  ∀ᵐ s ∂P, ∃ F : LocalMap k n, ∀ f, a s f = F f

variable (ha : LocalFamily P a)
include ha

lemma LocalFamily.limit {f : ℕ → localTests k n} {g : localTests k n}
    (ht : Tendsto f atTop (𝓝 g)) :
    ∀ᵐ s ∂P, Tendsto (fun i => a s (f i)) atTop (𝓝 (a s g)) := by
  filter_upwards [ha] with s hs
  obtain ⟨F,hF⟩ := hs
  simp only [hF]
  exact (F.continuous.tendsto _).comp ht

theorem LocalFamily.extend (h : OnSamples P a) :
    ∃ (J : Jets) (M : ℕ), ∀ f,
      Integrable (fun s => a s f) P ∧ (∫ s, ‖a s f‖ ∂P) ≤ bill J M f := by
  obtain ⟨J,M,h⟩ := h
  refine ⟨J,M,fun f => ?_⟩
  obtain ⟨u,hu⟩ := approximate_local f
  exact fatou_cost (a:=fun i s => a s (sampleAt k n (u i)))
    (fun i => (h (u i)).1) (((bill_continuous J M).tendsto f).comp hu)
    (fun i => (h (u i)).2) (ha.limit hu)

lemma LocalFamily.sub (f g : localTests k n) :
    (fun s => a s (f-g)) =ᵐ[P] fun s => a s f - a s g := by
  filter_upwards [ha] with s hs
  obtain ⟨F,hF⟩ := hs
  simp only [hF,map_sub]

lemma LocalFamily.costs (h : ∀ f, Integrable (fun s => a s f) P) :
    Costs (fun (_ : Unit) f => ∫ s, ‖a s f‖ ∂P) where
  closed _ t := by
    apply IsSeqClosed.isClosed
    intro f g hf hg
    exact (fatou_cost (a:=fun i s => a s (f i)) (fun i => h _)
      (tendsto_const_nhds (x:=t)) hf (ha.limit hg)).2
  sub _ f g := by
    rw [← integral_add (h f).norm (h g).norm]
    apply integral_mono_ae (h _).norm ((h f).norm.add (h g).norm)
    filter_upwards [ha.sub f g] with s hs
    rw [hs]
    exact norm_sub_le _ _
  scale _ z f := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ha] with s hs
    obtain ⟨F,hF⟩ := hs
    simp only [hF,map_smul,norm_smul]

theorem LocalFamily.samples_iff :
    OnSamples P a ↔ ∀ f, Integrable (fun s => a s f) P := by
  constructor
  · intro hs f
    obtain ⟨J,M,h⟩ := ha.extend hs
    exact (h f).1
  intro h
  obtain ⟨J,M,hM⟩ := (ha.costs h).bound (fun f => ⟨_,fun _ => le_rfl⟩)
  exact ⟨J,M,fun i => ⟨h _,hM _ ()⟩⟩

theorem LocalFamily.mean (h : OnSamples P a) :
    ∃ T : LocalMap k n, ∀ f, (∫ s, a s f ∂P) = T f := by
  obtain ⟨J,M,hM⟩ := ha.extend h
  have hi := ha.samples_iff.mp h
  let A := fun f => ∫ s, a s f ∂P
  let T : LocalMap k n := {
    toFun := A
    map_add' := fun f g => by
      unfold A
      rw [← integral_add (hi f) (hi g)]
      apply integral_congr_ae
      filter_upwards [ha] with s hs
      obtain ⟨F,hF⟩ := hs
      simp only [hF,map_add]
    map_smul' := fun z f => by
      unfold A
      rw [← integral_smul]
      apply integral_congr_ae
      filter_upwards [ha] with s hs
      obtain ⟨F,hF⟩ := hs
      simp only [hF,map_smul,RingHom.id_apply]
    cont := continuous_of_bill A (J:=J) (M:=M) fun f g => by
      unfold A
      rw [← integral_sub (hi f) (hi g),← integral_congr_ae (ha.sub f g)]
      exact (norm_integral_le_integral_norm _).trans (hM _).2 }
  exact ⟨T,fun _ => rfl⟩

end ChargeLimit.Ordered
