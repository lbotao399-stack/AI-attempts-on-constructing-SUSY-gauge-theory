import LatticeDag.SectorNodes

/-! Extend the word averages to an arbitrary common joint Schwartz test.
This isolates the density argument in Sectors.sectorContinuation_of_leaves. -/
noncomputable section
open scoped SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter GoT LatticeGap LatticeDag.Sectors
namespace PhysicalSector
variable {T : Theory} {D : Decomposition T} {k : ℕ}

set_option maxHeartbeats 800000 in
theorem averaged (dense : ProductsDense) (hT : Operators T) (hD : Decomposes D)
    (V : Fin k → T.L) (Φ : 𝓢(Fin k → E4, ℂ) →L[ℂ] T.H) (hΦ : IsSmearing T V Φ)
    (Φa : ∀ a : D.Λ, 𝓢(Fin k → E4, ℂ) →L[ℂ] (D.F a).H)
    (hΦa : ∀ a, Operators (D.F a).theory → IsSmearing (D.F a).theory V (Φa a))
    (Q : 𝓢(Fin k → E4, ℂ)) :
    Integrable (fun a => ⟪((D.F a).Ω : (D.F a).H), Φa a Q⟫_ℂ) D.μ ∧
    ∫ a, ⟪((D.F a).Ω : (D.F a).H), Φa a Q⟫_ℂ ∂D.μ = ⟪(T.Ω : T.H), Φ Q⟫_ℂ := by
  classical
  let one : Combo T := Finsupp.single [] 1
  have one_mem : one ∈ cpt T := Finsupp.single_mem_supported ℂ _ (by intro p hp; simp at hp)
  have vone (F : Sector T) : vec F one = F.Ω := by simp [one, vec_single, LatticeDag.Sectors.word]
  have onP {P} (hP : P ∈ Submodule.span ℂ (products k)) :
      Integrable (fun a => ⟪((D.F a).Ω : (D.F a).H), Φa a P⟫_ℂ) D.μ ∧
      ∫ a, ⟪((D.F a).Ω : (D.F a).H), Φa a P⟫_ℂ ∂D.μ = ⟪(T.Ω : T.H), Φ P⟫_ℂ ∧
      ∀ ε > 0, ‖Φ P‖ ≤ ε → ∫ a, ‖⟪((D.F a).Ω : (D.F a).H), Φa a P⟫_ℂ‖ ∂D.μ ≤ ε := by
    obtain ⟨X, hX, eX⟩ := combo_of_span V hP
    have eT : Φ P = _ := eX (whole T) Φ hΦ
    have e : ∀ᵐ a ∂D.μ, Φa a P = (vec (D.F a) X : (D.F a).H) :=
      hD.operators.mono fun a ha => eX (D.F a) _ (hΦa a ha)
    obtain ⟨i, I⟩ := average hT.fields hD.average (good_fields hD) hX one_mem
    obtain ⟨i2, I2⟩ := average_sq hT.fields hD.average (good_fields hD) hX
    simp only [vone] at i I
    have e' : (fun a => ⟪((D.F a).Ω : (D.F a).H), Φa a P⟫_ℂ) =ᵐ[D.μ]
        fun a => ⟪((D.F a).Ω : (D.F a).H), (vec (D.F a) X : (D.F a).H)⟫_ℂ :=
      e.mono fun a ha => by simp only [ha]
    refine ⟨i.congr e'.symm, ?_, fun ε ε0 le => ?_⟩
    · rw [integral_congr_ae e', I, eT]
    · have b : ∀ᵐ a ∂D.μ, ‖⟪((D.F a).Ω : (D.F a).H), Φa a P⟫_ℂ‖ ≤
          (2 * ε)⁻¹ * ‖(vec (D.F a) X : (D.F a).H)‖ ^ 2 + ε / 2 := by
        filter_upwards [e, hD.operators] with a ha hb
        rw [ha]
        refine (norm_inner_le_norm _ _).trans ?_
        rw [show ‖((D.F a).Ω : (D.F a).H)‖ = 1 from hb.fields.vacuum_norm, one_mul]
        generalize ‖(vec (D.F a) X : (D.F a).H)‖ = x
        have : (2 * ε)⁻¹ * x ^ 2 + ε / 2 - x = (2 * ε)⁻¹ * (x - ε) ^ 2 := by field_simp; ring
        have : 0 ≤ (2 * ε)⁻¹ * (x - ε) ^ 2 := by positivity
        linarith
      refine (integral_mono_ae (i.congr e'.symm).norm ((i2.const_mul _).add (integrable_const _)) b).trans ?_
      change ∫ a, ((2 * ε)⁻¹ * ‖(vec (D.F a) X : (D.F a).H)‖ ^ 2 + ε / 2) ∂D.μ ≤ ε
      rw [integral_add (i2.const_mul _) (integrable_const _), integral_const_mul, I2, integral_const]
      rw [eT] at le
      simp only [measureReal_univ_eq_one, one_smul]
      calc _ ≤ (2 * ε)⁻¹ * ε ^ 2 + ε / 2 := by gcongr
        _ = ε := by field_simp; ring
  obtain ⟨p, hp, lim⟩ := mem_closure_iff_seq_limit.mp (dense k Q)
  have key := limit_average (μ := D.μ) (u := fun n a => ⟪((D.F a).Ω : (D.F a).H), Φa a (p n)⟫_ℂ)
    (v := fun a => ⟪((D.F a).Ω : (D.F a).H), Φa a Q⟫_ℂ) (c := ⟪(T.Ω : T.H), Φ Q⟫_ℂ)
    (fun n => (onP (hp n)).1)
    (Eventually.of_forall fun a => tendsto_const_nhds.inner (((Φa a).continuous.tendsto _).comp lim))
    (by
      simp only [fun n => (onP (hp n)).2.1]
      exact tendsto_const_nhds.inner ((Φ.continuous.tendsto _).comp lim))
    (fun ε ε0 => by
      have c := ((Φ.continuous.tendsto _).comp lim).cauchySeq
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp c ε ε0
      refine ⟨N, fun n hn m hm => ?_⟩
      have := (onP (Submodule.sub_mem _ (hp n) (hp m))).2.2 ε ε0 (by
        rw [map_sub, ← dist_eq_norm]; exact (hN n hn m hm).le)
      simpa only [map_sub, inner_sub_right] using this)
  exact key

#print axioms PhysicalSector.averaged
end PhysicalSector
