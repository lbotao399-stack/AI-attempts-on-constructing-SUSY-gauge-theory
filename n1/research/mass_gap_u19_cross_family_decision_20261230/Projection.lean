import LatticeGap.Checks

/-! Independent client of the proposed sector interface. -/
noncomputable section
open scoped InnerProductSpace ComplexConjugate Topology
open LatticeGap MeasureTheory Filter Set GoT GoT.PoincareRep GoT.CalculusLaws
namespace U19Review
variable {T : Theory}

theorem spectral_support (K : T.U.Calculus) {d : ℝ} (sp : T.U.SpectrumIn (gapped d))
    (v : T.H) : K.μ v (gapped d)ᶜ = 0 := by
  let c : T.U.BorelCalculus := { K with }
  haveI := K.finite v
  have closed : IsClosed (gapped d) := by
    have h : Continuous fun p : E4 => p 0 := by fun_prop
    have h' : Continuous spaceSq := by unfold spaceSq; fun_prop
    exact isClosed_singleton.union ((isClosed_le continuous_const h).inter
      (isClosed_le continuous_const ((h.pow 2).sub h')))
  by_contra h
  obtain ⟨S,sub,comp,pos⟩ := closed.isOpen_compl.exists_lt_isCompact (bot_lt_iff_ne_bot.mpr h)
  obtain ⟨χ, -, supp, one, -⟩ := Band.exists_cutoff comp closed.isOpen_compl sub
  have zero : Band.smear T.U (Band.ofSym χ) v = 0 :=
    sp _ (by rw [Band.symbol_ofSym]; exact disjoint_left.mpr fun _ hp => supp hp) v
  rw [smear_read c, Band.symbol_ofSym, read_eq_zero c (test_bdd χ), ae_iff] at zero
  apply pos.ne'
  exact measure_mono_null (fun p hp => by
    have hx : χ p = 1 := (eventually_nhdsSet_iff_forall.mp one p hp).self_of_nhds
    simp [hx]) zero

theorem projector (K : T.U.Calculus) (W : Wightman T) {d : ℝ}
    (hd : 0 < d) (sp : T.U.SpectrumIn (gapped d)) (v : T.H) :
    K.read ({p : E4 | p 0 ≤ d / 2}.indicator 1) v =
      ⟪(T.Ω : T.H),v⟫_ℂ • (T.Ω : T.H) := by
  let c : T.U.BorelCalculus := { K with }
  let f : E4 → ℂ := {p : E4 | p 0 ≤ d / 2}.indicator 1
  have hf : BddSymbol f := ind_bdd _
  have fix (x : E4) : T.U.trans x (K.read f v) = K.read f v := by
    have hμ : ∀ᵐ p ∂c.μ v, p ∈ gapped d := by
      rw [ae_iff]
      exact spectral_support K sp v
    have hm := mul_bdd (character_bdd x) hf
    have b := add_bdd hm (mul_bdd (const_bdd (-1)) hf)
    have z := (read_eq_zero c b v).mpr (by
      filter_upwards [hμ] with p hp
      rcases hp with rfl | ⟨hp,hmass⟩
      · simp [character]
      · have hi : d / 2 < p 0 := by
          have nn : 0 ≤ spaceSq p := Finset.sum_nonneg fun _ _ => sq_nonneg _
          nlinarith
        simp [f,not_le.mpr hi])
    rw [c.add _ _ hm (mul_bdd (const_bdd (-1)) hf), c.smul _ _ hf,
        c.mul _ _ (character_bdd x) hf, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.mul_apply, c.trans, ContinuousLinearMap.smul_apply,
        neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at z
    exact z
  have vac : K.read f (T.Ω : T.H) = T.Ω := by
    apply (K.low _ _).mp
    intro g hg
    have z : symbol g 0 = 0 := by
      by_contra hz
      have mem : (0 : E4) ∈ tsupport (symbol g) := subset_tsupport _ hz
      exact disjoint_left.mp hg mem (show (0 : E4) 0 ≤ d/2 by simpa using (half_pos hd).le)
    simpa [W.vacuum_trans,integral_smul_const,symbol] using
      congrArg (fun a : ℂ => a • (T.Ω : T.H)) z
  have real : (fun p => conj (f p)) = f := by
    ext p
    by_cases h : p 0 ≤ d/2 <;> simp [f,h]
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (W.vacuum_unique _ fix)
  have eq := K.star f hf (T.Ω : T.H) v
  rw [real,vac,← ha,inner_smul_right,inner_self_eq_norm_sq_to_K,W.vacuum_norm] at eq
  change K.read f v = _
  rw [← ha,eq]
  simp

theorem exact_sector (G : Good T) :
    T.U.P 0 T.Ω = 0 ∧ ∃ (K : T.U.Calculus) (m : ℝ), 0 < m ∧
    (∀ v, K.read ({p : E4 | p 0 ∈ Icc 0 m}.indicator 1) v =
       ⟪(T.Ω : T.H),v⟫_ℂ • (T.Ω : T.H)) ∧
    ∀ v, K.μ v (gapped m)ᶜ = 0 := by
  obtain ⟨K⟩ := LatticeGap.Zero.calculus G.wightman
  obtain ⟨d, hd, sp, -⟩ := G.gap
  refine ⟨?_, K, d/2, half_pos hd, ?_, ?_⟩
  · have vac : (fun x => T.U.trans x (T.Ω : T.H)) = fun _ => (T.Ω : T.H) :=
      funext G.wightman.vacuum_trans
    apply Subtype.ext
    simp [PoincareRep.P, PoincareRep.gen, vac]
  · intro v
    let c : T.U.BorelCalculus := { K with }
    let f : E4 → ℂ := {p : E4 | p 0 ∈ Icc 0 (d/2)}.indicator 1
    have hf : BddSymbol f := by
      refine ⟨measurable_one.indicator (measurableSet_Icc.preimage
        (show Measurable (fun p : E4 => p 0) by fun_prop)), 1, fun p => ?_⟩
      by_cases h : 0 ≤ p 0 ∧ p 0 ≤ d/2 <;> simp [f, Set.indicator, h]
    have hμ : ∀ᵐ p ∂c.μ v, p ∈ forwardCone := by rw [ae_iff]; exact K.support v
    have b := add_bdd hf (mul_bdd (const_bdd (-1)) (ind_bdd (d/2)))
    have z := (read_eq_zero c b v).mpr (by
      filter_upwards [hμ] with p hp
      by_cases hi : p 0 ≤ d/2 <;> simp [f, Set.indicator, mem_Icc, hp.1, hi])
    rw [c.add _ _ hf (mul_bdd (const_bdd (-1)) (ind_bdd (d/2))),
        c.smul _ _ (ind_bdd (d/2)), ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at z
    exact z.trans (projector K G.wightman hd sp v)
  · intro v
    apply measure_mono_null _ (spectral_support K sp v)
    apply compl_subset_compl.mpr
    rintro p (rfl | ⟨hp, hm⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hp, le_trans (by nlinarith : (d/2)^2 ≤ d^2) hm⟩

/-- Select only after intersecting the exceptional sets of the field and sector tests. -/
theorem selected (h : Final) :
    ∃ (tr : Trajectory) (R : Renormalization tr) (v : Vacua), IsLatticeLimit R v ∧
    ∃ l, Good (v.T l) ∧ Function.Surjective (v.read l) ∧
      (∀ k (V : Fin k → Label), Continues (v.T l) (fun j => v.read l (V j)) (v.W l k V)) ∧
      (∃ w : (v.T l).U.smooth, w ≠ 0 ∧
        ⟪((v.T l).Ω : (v.T l).H), (w : (v.T l).H)⟫_ℂ = 0) ∧
      (v.T l).U.P 0 (v.T l).Ω = 0 ∧
      ∃ (K : (v.T l).U.Calculus) (m : ℝ), 0 < m ∧
        (∀ u, K.read ({p : E4 | p 0 ∈ Icc 0 m}.indicator 1) u =
          ⟪((v.T l).Ω : (v.T l).H),u⟫_ℂ • ((v.T l).Ω : (v.T l).H)) ∧
        ∀ u, K.μ u (gapped m)ᶜ = 0 := by
  obtain ⟨tr,R,v,lim,good⟩ := h
  haveI := v.prob
  obtain ⟨l, hg, onto, cont, exc⟩ :=
    (good.and (lim.onto.and (lim.continues.and (excited_of_good lim good)))).exists
  exact ⟨tr,R,v,lim,l,hg,onto,cont,exc,exact_sector hg⟩

#print axioms U19Review.spectral_support
#print axioms U19Review.projector
#print axioms U19Review.exact_sector
#print axioms U19Review.selected
end U19Review
