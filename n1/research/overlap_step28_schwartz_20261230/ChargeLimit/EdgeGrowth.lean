import ChargeLimit.DampedJets

/-! Along a ray towards the real edge, strict damping gives
Schwartz cutoffs at positive heights. For weak damping, including
height zero, we control their action on Schwartz tests. The same polynomial bound works on a whole interval. -/
noncomputable section
open Filter Set
open scoped ContDiff Topology SchwartzMap
namespace ChargeLimit.Tubes

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : V → ℂ} {c B t : ℝ} {L : V →L[ℝ] ℂ}

lemma Damped.smul (hd : Damped g L B c) (ht : 0 ≤ t) :
    Damped g (t • L) (t*B) (t*c) := by
  intro x hx
  simpa only [smul_apply,Complex.real_smul,Complex.re_ofReal_mul,mul_sub,
    mul_assoc] using mul_le_mul_of_nonneg_left (hd x hx) ht

def edgeFactor (g : V → ℂ) (L : V →L[ℝ] ℂ) (t : ℝ) (x : V) :=
  g x * Complex.exp ((t • L) x)

lemma edge_smooth (hg : Function.HasTemperateGrowth g) (L : V →L[ℝ] ℂ) :
    ContDiff ℝ ∞ (fun z : ℝ × V => edgeFactor g L z.1 z.2) := by
  apply (hg.1.comp contDiff_snd).mul
  exact ((contDiff_fst.smul contDiff_const).clm_apply contDiff_snd).cexp

lemma edge_bound (hg : Function.HasTemperateGrowth g) (hd : Damped g L B c) (hc : 0 ≤ c)
    (r : ℝ) (hr : 0 ≤ r) (n : ℕ) :
    ∃ p C, 0 ≤ C ∧ ∀ t ∈ Icc 0 r, JetBound (edgeFactor g L t) n p C := by
  let R := 1 + r * ‖L‖
  have hR : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  obtain ⟨p,C,hC,h⟩ := uniform_temperate hg (r*|B|) hR n
  refine ⟨p,C,hC,fun t ht => h (t • L) ?_ ?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans
      (le_add_of_nonneg_left zero_le_one)
  intro x hx
  have h1 := mul_le_mul_of_nonneg_left (le_abs_self B) ht.1
  have h2 := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg B)
  rw [zero_mul,sub_zero]
  exact (hd.smul ht.1 x hx).trans ((sub_le_self _
    (mul_nonneg (mul_nonneg ht.1 hc) (norm_nonneg _))).trans (h1.trans h2))

lemma edge_growth (hg : Function.HasTemperateGrowth g) (hd : Damped g L B c)
    (hc : 0 ≤ c) (ht : 0 ≤ t) : Function.HasTemperateGrowth (edgeFactor g L t) := by
  refine ⟨hg.1.mul (t • L).contDiff.cexp,fun n => ?_⟩
  obtain ⟨p,C,_,he⟩ := edge_bound hg hd hc t ht n
  exact ⟨p,C,he t ⟨ht,le_rfl⟩ n le_rfl⟩

def edgeTest (g : V → ℂ) (L : V →L[ℝ] ℂ) (f : 𝓢(V,ℂ)) (t : ℝ) :=
  SchwartzMap.smulLeftCLM ℂ (edgeFactor g L t) f

lemma edge_apply (hg : Function.HasTemperateGrowth g) (hd : Damped g L B c)
    (hc : 0 ≤ c) (ht : 0 ≤ t) (f : 𝓢(V,ℂ)) (x : V) :
    edgeTest g L f t x = edgeFactor g L t x * f x :=
  SchwartzMap.smulLeftCLM_apply_apply (edge_growth hg hd hc ht) f x

variable [FiniteDimensional ℝ V]

theorem edge_limit (hg : Function.HasTemperateGrowth g) (hd : Damped g L B c)
    (hc : 0 ≤ c) (f : 𝓢(V,ℂ)) :
    Tendsto (edgeTest g L f) (𝓝[>] 0) (𝓝 (edgeTest g L f 0)) := by
  have he : ContinuousOn (edgeTest g L f) (Ici 0) := by
    rw [continuousOn_iff_continuous_restrict]
    refine continuous_multiplied f _ Subtype.val continuous_subtype_val _ (edge_smooth hg L)
      (fun a x => edge_apply hg hd hc a.property f x) ?_
    intro a n
    obtain ⟨p,C,hC,h⟩ := edge_bound hg hd hc (a.val + 1)
      (add_nonneg a.property zero_le_one) n
    refine ⟨p,C,hC,?_⟩
    filter_upwards [continuous_subtype_val.continuousAt.eventually_lt
      continuousAt_const (lt_add_one a.val)] with b hb
    exact h b ⟨b.property,hb.le⟩
  exact (he 0 (by simp)).mono Ioi_subset_Ici_self

end ChargeLimit.Tubes
