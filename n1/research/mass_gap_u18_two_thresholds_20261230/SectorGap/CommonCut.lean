import SectorGap.Projection
import GoT.Proof.EnergyDense

/-!
# A common closed cut from joint support

For a fixed lower bound d on the invariant mass away from zero,
every energy cut in [0,d/2] equals the zero cut. Use uniqueness only
at zero, and the common support to obtain all the other conclusions.
-/

noncomputable section

open scoped InnerProductSpace
open MeasureTheory Filter Set GoT

namespace SectorGap

variable {T : Theory}

theorem gapped_anti {d e : ℝ} (he : 0 ≤ e) (ed : e ≤ d) :
    gapped d ⊆ gapped e := by
  rintro p (h | ⟨h,b⟩)
  · exact Or.inl h
  · exact Or.inr ⟨h,(pow_le_pow_left₀ he ed 2).trans b⟩

theorem spectrum_mono {d e : ℝ} (s : T.U.SpectrumIn (gapped d))
    (he : 0 ≤ e) (ed : e ≤ d) : T.U.SpectrumIn (gapped e) :=
  fun f hf => s f (hf.mono_right (gapped_anti he ed))

theorem cut_at_zero {d t : ℝ} (s : T.U.SpectrumIn (gapped d))
    (ht : 0 ≤ t) (td : t < d) (K : T.U.Calculus) :
    T.U.cut t = T.U.cut 0 := by
  have b (x : ℝ) : BddSymbol ({p : E4 | p 0 ∈ Icc (0 : ℝ) x}.indicator 1) := by
    refine ⟨measurable_one.indicator (measurableSet_Icc.preimage
      (show Measurable fun p : E4 => p 0 by fun_prop)),1,?_⟩
    intro p
    rw [Set.indicator_apply]
    split <;> simp
  rw [← read_closed_cut K t,← read_closed_cut K 0]
  apply CalculusLaws.op_ext
  intro v
  rw [K.measure _ (b t), K.measure _ (b 0)]
  have mem : ∀ᵐ p ∂K.μ v, p ∈ gapped d := by
    rw [ae_iff]
    exact null_off_closed K (closed_mass_set d) s v
  refine integral_congr_ae (mem.mono fun p hp => ?_)
  rcases hp with rfl | ⟨h,k⟩
  · simp [ht]
  · have high : t < p 0 := by
      by_contra hno
      have a := pow_lt_pow_left₀ (lt_of_le_of_lt (le_of_not_gt hno) td) h
        (by decide : (2:ℕ) ≠ 0)
      have b : 0 ≤ spaceSq p := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    simp only [Set.indicator_apply,Set.mem_setOf_eq,Set.mem_Icc,not_le.mpr high,
      not_le.mpr (ht.trans_lt high),and_false,if_false]

theorem common_cut {m d : ℝ} (g : PhysicalGap T m)
    (future : T.U.SpectrumIn forwardCone) (s : T.U.SpectrumIn (gapped d)) (hd : 0 < d) :
    PhysicalGap T (d/2) := by
  obtain ⟨K⟩ := g.exists_calculus
  have eq (t : ℝ) (h : t ∈ Icc 0 (d/2)) (v : T.H) :
      T.U.cut t v = ⟪(T.Ω : T.H),v⟫_ℂ • (T.Ω : T.H) := by
    rw [cut_at_zero s h.1 (h.2.trans_lt (half_lt_self hd)) K]
    exact g.projection _ ⟨le_rfl,g.positive.le⟩ v
  have e := spectrum_mono s (half_pos hd).le (half_lt_self hd).le
  refine ⟨half_pos hd,g.ground,eq,?_,e,⟨K⟩,
    fun J => null_off_closed J (closed_mass_set _) e⟩
  intro w hw
  refine (Proof.EnergyDense Proof.SymbolBound T.H T.U future).2.2.1 (d/2) (half_pos hd).le w
    fun v hv => ?_
  have a := eq _ ⟨(half_pos hd).le,le_rfl⟩ v
  rw [BandFrame.cut_self T.U hv] at a
  rw [a,inner_smul_left,hw,mul_zero]

end SectorGap

#print axioms SectorGap.gapped_anti
#print axioms SectorGap.spectrum_mono
#print axioms SectorGap.cut_at_zero
#print axioms SectorGap.common_cut
