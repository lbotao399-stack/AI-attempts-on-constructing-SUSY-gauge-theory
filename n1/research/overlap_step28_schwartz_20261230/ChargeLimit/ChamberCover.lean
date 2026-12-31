import ChargeLimit.PointKernel
import ChargeLimit.Uniform
import Mathlib.Topology.Compactness.SigmaCompact

/-! Compact exhaustion of the strict chamber at each order, including
order zero. Each support subspace is closed in the Schwartz space. -/
noncomputable section
open Paper Filter Set Topology
open scoped SchwartzMap Uniformity
namespace ChargeLimit.Ordered

def exhaustion (k : ℕ) : CompactExhaustion (chamber k) := by
  letI := (chamber_open k).locallyCompactSpace
  exact CompactExhaustion.choice _

def panel (k n : ℕ) : Set (Points k) := Subtype.val '' (exhaustion k n)

lemma panel_compact (k n : ℕ) : IsCompact (panel k n) :=
  ((exhaustion k).isCompact n).image continuous_subtype_val

lemma panel_inside (k n : ℕ) : panel k n ⊆ chamber k := by
  rintro _ ⟨x,_,rfl⟩
  exact x.property

variable {k n : ℕ}

lemma panel_covers {K : Set (Points k)} (hc : IsCompact K) (ho : K ⊆ chamber k) :
    ∃ n, K ⊆ panel k n := by
  let J := (Subtype.val : chamber k → Points k) ⁻¹' K
  have he : Subtype.val '' J = K :=
    image_preimage_eq_of_subset (by rwa [Subtype.range_val])
  have hk : IsCompact J := IsEmbedding.subtypeVal.isCompact_iff.mpr (he.symm ▸ hc)
  obtain ⟨n,hn⟩ := (exhaustion k).exists_superset_of_isCompact hk
  exact ⟨n,he ▸ image_mono (f:=Subtype.val) hn⟩

def localTests (k n : ℕ) : Submodule ℂ 𝓢(Points k,ℂ) where
  carrier := {f | ∀ x ∉ panel k n, f x = 0}
  add_mem' := by
    intro f g hf hg x hx
    rw [add_apply,hf x hx,hg x hx,add_zero]
  smul_mem' := by
    intro a f hf x hx
    rw [smul_apply,hf x hx,smul_zero]
  zero_mem' := fun _ _ => rfl

lemma local_support {f : 𝓢(Points k,ℂ)} :
    f ∈ localTests k n ↔ tsupport f ⊆ panel k n := by
  constructor
  · intro h
    refine closure_minimal ?_ (panel_compact k n).isClosed
    intro x hx
    by_contra he
    exact hx (h x he)
  · exact fun h x hx => image_eq_zero_of_notMem_tsupport (fun hx' => hx (h hx'))

lemma local_order (f : localTests k n) : TimeOrdered f.val :=
  have hs := local_support.mp f.property
  ⟨(panel_compact k n).of_isClosed_subset (isClosed_tsupport _) hs,hs.trans (panel_inside k n)⟩

lemma order_iff_local {f : 𝓢(Points k,ℂ)} :
    TimeOrdered f ↔ ∃ n, f ∈ localTests k n := by
  constructor
  · intro h
    exact (panel_covers h.1 h.2).imp fun _ h => local_support.mpr h
  · rintro ⟨n,hn⟩
    exact local_order (k:=k) (n:=n) ⟨f,hn⟩

def evaluateAt (x : Points k) : 𝓢(Points k,ℂ) →L[ℂ] ℂ :=
  (BoundedContinuousFunction.evalCLM ℂ x).comp
    (SchwartzMap.toBoundedContinuousFunctionCLM ℂ (Points k) ℂ)

theorem local_closed (k n : ℕ) : IsClosed (localTests k n : Set 𝓢(Points k,ℂ)) := by
  have he : (localTests k n : Set 𝓢(Points k,ℂ)) =
      ⋂ x ∉ panel k n, {f | evaluateAt x f = 0} := by
    ext f
    simp only [mem_iInter,mem_setOf_eq]
    rfl
  rw [he]
  exact isClosed_iInter fun x => isClosed_iInter fun _ =>
    isClosed_eq (evaluateAt x).continuous continuous_const

theorem local_baire (k n : ℕ) : BaireSpace (localTests k n) := by
  letI : (𝓤 𝓢(Points k,ℂ)).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  letI : CompleteSpace 𝓢(Points k,ℂ) := XuGap.NativeSchwartz.test_complete (Points k)
  letI := (local_closed k n).isCompletelyPseudoMetrizableSpace
  infer_instance

end ChargeLimit.Ordered
