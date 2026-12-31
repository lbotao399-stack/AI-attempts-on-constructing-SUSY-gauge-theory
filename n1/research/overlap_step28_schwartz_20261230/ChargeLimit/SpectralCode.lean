import ChargeLimit.Quadrature
import ChargeLimit.Continuity

/-! Countable simultaneous observers for the spectrum condition.
Neither a common Hilbert space nor a countable list of sectors is
required. -/
noncomputable section
open Paper Filter MeasureTheory TopologicalSpace
open scoped Topology InnerProductSpace
namespace ChargeLimit.GNS
open Physical Ordered Realization

def outside : Set Test := {f | ∀ p : Fin 4 → ℝ, 0 ≤ p 3 → 0 ≤ lorentzForm p p →
    ∫ x : X, Complex.exp (Complex.I * lorentzForm p x) * f x = 0}

def zeroTest (m : Word → ℂ) (f : Test) (w : Word) : Prop :=
  Tendsto (fun n => square m (quadrature f (ket w) n)) atTop (𝓝 0)

def spectralTable (m : Word → ℂ) : Prop :=
  ∀ f ∈ outside, ∀ w, CompactWord w → zeroTest m f w

lemma dense_outside (B : TestFamily) :
    ∃ F : Set Test, F.Countable ∧ F ⊆ outside ∧ outside ⊆ closure F := by
  letI : SeparableSpace Test := ⟨B.letters,B.countable_letters,B.dense_letters⟩
  haveI : (uniformity Test).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  haveI : SecondCountableTopology Test := UniformSpace.secondCountable_of_separable _
  obtain ⟨F,hf,hd⟩ := exists_countable_dense (↥outside)
  refine ⟨Subtype.val '' F,hf.image _,?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  intro f hh
  exact image_closure_subset_closure_image continuous_subtype_val ⟨⟨f,hh⟩,hd _,rfl⟩

variable {T : QuantumTheory} (W : SectorBase T)

lemma zeroTest_iff (f : Test) (w : Word) :
    zeroTest (vacuumNumber (kinBase W)) f w ↔
      (translations W).smear f (vec (kinBase W) w) = 0 := by
  have ht := square_tend W f (ket w)
  rw [evaluation_ket] at ht
  constructor
  · intro h
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (tendsto_nhds_unique ht h))
  · intro h
    simpa only [zeroTest,h,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] using ht

lemma spectrum_table (hs : SpectrumCondition T) :
    spectralTable (vacuumNumber (kinBase W)) :=
  fun f hf w _ => (zeroTest_iff W f w).mpr (hs f hf _)

lemma continuous_slot (a b : Word) (l : Paper.Field) :
    Continuous fun f => (vec (kinBase W) (a ++ (l,f)::b):T.H) := by
  let V := kinBase W
  let F := (product T a).comp (insertion V [] l (vec V b))
  have h (u : T.domain) : Continuous fun f => ⟪u,F f⟫_ℂ := by
    have he (f : Test) : ⟪u,F f⟫_ℂ = ⟪(reverseProduct T a u:T.H),
        (T.field l f (vec V b):T.H)⟫_ℂ := (product_adj V a u _).symm
    simp_rw [he]
    exact W.tempered _ _ _
  simp only [vec,product_append,product,Module.End.mul_apply]
  exact continuous_subtype_val.comp (strong_test F h)

lemma zero_operator (B : TestFamily) (f : Test)
    (h : ∀ w : B.Code, zeroTest (vacuumNumber (kinBase W)) f (B.decode w)) :
    (translations W).A f = 0 := by
  let L := (translations W).smear f
  have he (w : Word) : L (vec (kinBase W) w) = 0 := by
    apply B.extend_word (fun w => L (vec (kinBase W) w) = 0) _ _ w
    · exact fun a b l => isClosed_eq (L.continuous.comp (continuous_slot W a b l)) continuous_const
    · exact fun c => (zeroTest_iff W _ _).mp (h c)
  have hu (v : Formal) : L (evaluation (kinBase W) v) = 0 := by
    induction v using atom_induction with
    | hz => simp
    | ha u v hu hv => rw [map_add,map_add,hu,hv,add_zero]
    | hs z w => rw [map_smul,map_smul,evaluation_ket,he,smul_zero]
  refine Subtype.ext (ContinuousLinearMap.ext fun x => ?_)
  exact (Realization.total W).induction_on x (isClosed_eq L.continuous (continuous_const (y:=0))) hu

theorem spectrum_codes (B : TestFamily) {F : Set Test} (hf : outside ⊆ closure F)
    (h : ∀ f ∈ F, ∀ w : B.Code, zeroTest (vacuumNumber (kinBase W)) f (B.decode w)) :
    SpectrumCondition T := by
  have hz : ∀ f ∈ closure F, (translations W).A f = 0 :=
    closure_minimal (s:=(F)) (t:={f | (translations W).A f = 0})
      (fun f he => zero_operator W B f (h f he))
      (isClosed_eq (translations W).A.continuous continuous_const)
  intro f he v
  exact congrArg (fun a : (translations W).algebra => a.val v) (hz f (hf he))

end ChargeLimit.GNS
