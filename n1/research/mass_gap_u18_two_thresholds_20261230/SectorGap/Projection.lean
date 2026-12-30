import GoT.Proof.BandFrame
import GoT.Proof.BorelCalculus
import GoT.Proof.CalculusLaws
import GoT.Proof.JointSpectrum
import GoT.Proof.LowEnergy
import GoT.Proof.SymbolBound
import GoT.Proof.VectorMeasure

/-!
# The closed low-energy projection on the whole space of a sector

The lower form bound in `GoT.MassGap` is only stated on smooth vectors.
Apply it to the part of a *band projection* perpendicular to the vacuum.
There is no differentiability assumption on the vector being projected.
-/

noncomputable section

open scoped InnerProductSpace ComplexConjugate
open Complex Filter Topology Set MeasureTheory GoT

namespace SectorGap

variable {T : Theory}

/-- A closed cut and an invariant-mass bound with one common threshold.
The joint measures are those of this very translation representation.
The quantifier over calculi has a separate existence clause. -/
structure PhysicalGap (T : Theory) (m : ℝ) : Prop where
  positive : 0 < m
  ground : T.U.P 0 T.Ω = 0
  projection : ∀ t ∈ Icc (0 : ℝ) m, ∀ v : T.H,
    T.U.cut t v = ⟪(T.Ω : T.H), v⟫_ℂ • (T.Ω : T.H)
  form : ∀ w : T.U.smooth, ⟪(T.Ω : T.H), (w : T.H)⟫_ℂ = 0 →
    m * ‖(w : T.H)‖ ^ 2 ≤ (⟪(w : T.H), (T.U.P 0 w : T.H)⟫_ℂ).re
  spectrum : T.U.SpectrumIn (gapped m)
  exists_calculus : Nonempty T.U.Calculus
  support : ∀ K : T.U.Calculus, ∀ v : T.H, K.μ v (gapped m)ᶜ = 0

/-- Identify the subspace projection with the joint spectral calculus
on the literal closed energy interval. This identification is independent
of the gap, the vacuum, and the choice of calculus. -/
theorem read_closed_cut (K : T.U.Calculus) (t : ℝ) :
    K.read ({p : E4 | p 0 ∈ Icc (0 : ℝ) t}.indicator 1) = T.U.cut t := by
  let f := ({p : E4 | p 0 ≤ t}.indicator (1 : E4 → ℂ))
  have b : BddSymbol f := CalculusLaws.ind_bdd t
  have idemp : (fun p => f p * f p) = f := by
    ext1 p
    by_cases hp : p 0 ≤ t <;> simp [f, hp]
  have real : (fun p => conj (f p)) = f := by
    ext1 p
    by_cases hp : p 0 ≤ t <;> simp [f, hp]
  have pr : K.read f = T.U.cut t := by
    apply ContinuousLinearMap.ext
    intro v
    have mem : K.read f v ∈ T.U.low t := by
      rw [K.low]
      change K.read f (K.read f v) = _
      rw [← GoT.mul_apply_eq_comp, ← K.mul _ _ b b, idemp]
    refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero mem fun w hw => ?_).symm
    have fix : K.read f w = w := (K.low t w).mp hw
    rw [inner_sub_left, K.star _ b, real, fix, sub_self]
  rw [← pr]
  let g := ({p : E4 | p 0 ∈ Icc (0 : ℝ) t}.indicator (1 : E4 → ℂ))
  have bg : BddSymbol g := by
    refine ⟨measurable_one.indicator
      (measurableSet_Icc.preimage (show Measurable fun p : E4 => p 0 by fun_prop)), 1, ?_⟩
    intro p
    unfold g
    rw [Set.indicator_apply]
    split <;> simp
  apply CalculusLaws.op_ext
  intro v
  rw [K.measure _ bg, K.measure _ b]
  have co : ∀ᵐ p ∂K.μ v, p ∈ forwardCone := by rw [ae_iff]; exact K.support v
  refine integral_congr_ae (co.mono fun p hp => ?_)
  simp only [g,f,Set.indicator_apply,Set.mem_setOf_eq,Set.mem_Icc,hp.1,true_and]

/-- Every vector is in the domain of the projection. -/
theorem PhysicalGap.read {m : ℝ} (gap : PhysicalGap T m) (K : T.U.Calculus)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) m) (v : T.H) :
    K.read ({p : E4 | p 0 ∈ Icc (0 : ℝ) t}.indicator 1) v =
      ⟪(T.Ω : T.H), v⟫_ℂ • (T.Ω : T.H) := by
  rw [read_closed_cut K, gap.projection _ ht]

/-- The zero band also controls the generator. This uses no spectral gap. -/
theorem ground_energy (sp : T.U.SpectrumIn forwardCone)
    (h : ∀ x, T.U.trans x T.Ω = T.Ω) : T.U.P 0 T.Ω = 0 := by
  have le := Proof.LowEnergy Proof.SymbolBound T.H T.U sp 0 le_rfl
  have b := (le.2.2.2 0 T.Ω (BandFrame.invariant_low T.U le_rfl h)).2
  exact Subtype.ext (norm_le_zero_iff.mp (by simpa using b))

/-- This is the only step using the energy inequality. The strict inequality
on the two thresholds is essential for a *closed* projector. -/
theorem orthogonal_low_zero (sp : T.U.SpectrumIn forwardCone) {d t : ℝ}
    (lower : ∀ w : T.U.smooth, ⟪(T.Ω : T.H), (w : T.H)⟫_ℂ = 0 →
      d * ‖(w : T.H)‖ ^ 2 ≤ (⟪(w : T.H), (T.U.P 0 w : T.H)⟫_ℂ).re)
    (ht : 0 ≤ t) (lt : t < d) {v : T.H} (hv : v ∈ T.U.low t)
    (hperp : ⟪(T.Ω : T.H), v⟫_ℂ = 0) : v = 0 := by
  have le := Proof.LowEnergy Proof.SymbolBound T.H T.U sp t ht
  let w : T.U.smooth := ⟨v, le.2.1 hv⟩
  have b := (le.2.2.2 0 w hv).2
  have comp : d * ‖v‖ ^ 2 ≤ t * ‖v‖ ^ 2 := calc
    _ ≤ (⟪v, (T.U.P 0 w : T.H)⟫_ℂ).re := lower w hperp
    _ ≤ ‖⟪v, (T.U.P 0 w : T.H)⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖v‖ * ‖(T.U.P 0 w : T.H)‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (t * ‖v‖) := mul_le_mul_of_nonneg_left b (norm_nonneg _)
    _ = _ := by ring
  by_contra h
  exact (not_lt_of_ge comp) (mul_lt_mul_of_pos_right lt (sq_pos_of_pos (norm_pos_iff.mpr h)))

theorem closed_cut (sp : T.U.SpectrumIn forwardCone)
    (fixed : ∀ x, T.U.trans x T.Ω = T.Ω) (unit : ‖(T.Ω : T.H)‖ = 1) {d t : ℝ}
    (lower : ∀ w : T.U.smooth, ⟪(T.Ω : T.H), (w : T.H)⟫_ℂ = 0 →
      d * ‖(w : T.H)‖ ^ 2 ≤ (⟪(w : T.H), (T.U.P 0 w : T.H)⟫_ℂ).re)
    (ht : 0 ≤ t) (lt : t < d) (v : T.H) :
    T.U.cut t v = ⟪(T.Ω : T.H), v⟫_ℂ • (T.Ω : T.H) := by
  have a := BandFrame.invariant_low T.U ht fixed
  have h := BandFrame.cut_perp T.U t v _ a
  rw [inner_sub_right, sub_eq_zero] at h
  apply sub_eq_zero.mp
  apply orthogonal_low_zero sp lower ht lt
  · exact (T.U.low t).sub_mem (BandFrame.cut_mem T.U t v) ((T.U.low t).smul_mem _ a)
  · rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, unit]
    simp [h]

/-- `TheoryRecover.spectral_null` specialized to the original calculus,
without the extra Ward model or a second momentum convention. -/
theorem null_off_closed (K : T.U.Calculus) {S : Set E4} (cl : IsClosed S)
    (sp : T.U.SpectrumIn S) (v : T.H) : K.μ v Sᶜ = 0 := by
  let c : T.U.BorelCalculus := ⟨K.read, K.μ, K.finite, K.support, K.one, K.add, K.smul,
    K.mul, K.star, K.bound, K.measure, K.square, K.trans⟩
  refine measure_null_of_locally_null _ fun p hp => ?_
  obtain ⟨χ, _, sub, one, _⟩ := Band.exists_cutoff (isCompact_singleton (x := p))
    cl.isOpen_compl (singleton_subset_iff.mpr hp)
  have z : Band.smear T.U (Band.ofSym χ) v = 0 :=
    sp _ (by rw [Band.symbol_ofSym, disjoint_left]; exact fun q hq => sub hq) v
  rw [CalculusLaws.smear_read c, Band.symbol_ofSym,
    CalculusLaws.read_eq_zero c (CalculusLaws.test_bdd χ), ae_iff] at z
  have hlocal := eventually_nhdsSet_iff_forall.mp one p (mem_singleton p)
  exact ⟨{q | χ q ≠ 0}, mem_nhdsWithin_of_mem_nhds
    (hlocal.mono fun q hq => show χ q ≠ 0 by rw [hq]; exact one_ne_zero), z⟩

theorem closed_mass_set (m : ℝ) : IsClosed (gapped m) := by
  have ht : Continuous fun p : E4 => p 0 := by fun_prop
  have hs : Continuous spaceSq := by unfold spaceSq; fun_prop
  exact (isClosed_singleton (x := (0 : E4))).union
    ((isClosed_le continuous_const ht).inter
      (isClosed_le continuous_const ((ht.pow 2).sub hs)))

/-- The endpoint may carry an excited eigenstate at the original threshold.
Halving it gives an inclusive vacuum cut without changing the sector. -/
theorem physical_gap_of_massGap (sp : T.U.SpectrumIn forwardCone)
    (fixed : ∀ x, T.U.trans x T.Ω = T.Ω) (unit : ‖(T.Ω : T.H)‖ = 1)
    (gap : MassGap T) : ∃ m, PhysicalGap T m := by
  obtain ⟨d, hd, support, lower⟩ := gap
  have sub : gapped d ⊆ gapped (d / 2) := by
    rintro p (hp | ⟨hp, hm⟩)
    · exact Or.inl hp
    · exact Or.inr ⟨hp, le_trans (by nlinarith [sq_nonneg d] : (d / 2)^2 ≤ d^2) hm⟩
  have hsp : T.U.SpectrumIn (gapped (d / 2)) :=
    fun f hf => support f (hf.mono_right sub)
  exact ⟨d / 2, half_pos hd, ground_energy sp fixed,
    fun _ ht => closed_cut sp fixed unit lower ht.1 (ht.2.trans_lt (half_lt_self hd)),
    fun w hw => (mul_le_mul_of_nonneg_right (half_lt_self hd).le (sq_nonneg _)).trans (lower w hw),
    hsp, Proof.JointSpectrum (Proof.BorelCalculus (Proof.VectorMeasure Proof.SymbolBound))
      Proof.CalculusLaws T.H T.U sp, fun K => null_off_closed K (closed_mass_set _) hsp⟩

end SectorGap

#print axioms SectorGap.PhysicalGap.read
#print axioms SectorGap.physical_gap_of_massGap
