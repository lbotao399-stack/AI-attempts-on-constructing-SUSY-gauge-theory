import GapAverage.Frames.Basic

/-!
# Labels and operators in an arbitrary frame

The frame carries compactly supported words and their energy norms to the smooth vectors of the gap theorem.
-/

noncomputable section
open Complex MeasureTheory Matrix GoT GoT.Theory LatticeGap
open Paper (Space Field)
open TargetReconstruction (Ops Wightman Regular)
open GapFromTarget GapFromTarget.Dictionary
open scoped InnerProductSpace SchwartzMap ComplexConjugate

namespace GapAverage.Frames

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {j : (Field → ℂ) →ₗ[ℂ] V} {d : Fin 4 → V →ₗ[ℂ] V} {δ δstar : Fin 2 → V →ₗ[ℂ] V} {N : Names V}
  {F : TargetReconstruction.Theory V} {K : GoT.Theory} (fr : Frame o j d δ δstar N F K) (hF : Wightman o F) (hr : Regular F)

include fr in
private theorem labels (hg : Graded o j d δ δstar N) : LabelSpaces K ∧ LabelRotations K := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro n
    rw [fr.dim]
    haveI := hg.finite n
    infer_instance
  · intro v
    obtain ⟨v, rfl⟩ := fr.surjective v
    obtain ⟨n, hn⟩ := hg.top v
    refine ⟨n, ?_⟩
    rw [fr.dim]
    exact ⟨v, hn, rfl⟩
  · intro g n v hv
    rw [fr.dim] at hv ⊢
    obtain ⟨v, hv, rfl⟩ := hv
    exact ⟨o.rot g v, hg.rot g n v hv, (fr.rot g v).symm⟩
  · intro v ℓ
    obtain ⟨v, rfl⟩ := fr.surjective v
    obtain ⟨p, hp⟩ := o.polynomial v (ℓ.comp fr.q)
    exact ⟨p, fun A B => by rw [fr.rot]; exact hp A B⟩

private theorem energy_norm (E : Module.End ℂ F.domain) (hE : ∀ ψ : F.domain, (E ψ : F.H) = ψ + F.momentum 3 ψ)
    (k : ℕ) (ψ : F.domain) : ‖(K.U.energy k (e fr hF hr ψ) : K.H)‖ = ‖((E ^ k) ψ : F.H)‖ := by
  rw [energy_e, fr.i.norm_map]
  have a : (rep hF).energy k (dom hF hr ψ) = dom hF hr ((E ^ k) ψ) := by
    unfold PoincareRep.energy
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ' E, Module.End.mul_apply, Module.End.mul_apply, ih]
      apply Subtype.ext
      change ((E ^ k) ψ : F.H) + ((rep hF).P 0 (dom hF hr ((E ^ k) ψ)) : F.H) = (E ((E ^ k) ψ) : F.H)
      rw [momentum, hE]
      rfl
  rw [a, dom_coe]

private theorem pull_bound (s : Finset (ℕ × ℕ)) (C : ℝ) :
    ∃ (D : ℝ) (t : Finset (ℕ × ℕ)), ∀ h : GoT.Test,
      C * s.sup (schwartzSeminormFamily ℂ Space ℂ) (pull h) ≤
        D * t.sup (schwartzSeminormFamily ℂ E4 ℂ) h := by
  let p := s.sup (schwartzSeminormFamily ℂ Space ℂ)
  have hp : Continuous p := Seminorm.continuous_finsetSup fun i _ =>
    (schwartz_withSeminorms ℂ Space ℂ).continuous_seminorm i
  obtain ⟨t, B, _, hB⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ E4 ℂ)
    (p.comp pull.toLinearMap) (hp.comp pull.continuous)
  refine ⟨|C| * B, t, fun h => ?_⟩
  rw [mul_assoc]
  exact mul_le_mul (le_abs_self C) (hB h) (apply_nonneg p (pull h)) (abs_nonneg C)

private theorem compact_pull (f : TargetReconstruction.Test) (hf : HasCompactSupport f) :
    ∃ h : GoT.Test, HasCompactSupport h ∧ pull h = f := by
  let h := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ pt.toContinuousLinearEquiv f
  refine ⟨h, hf.comp_homeomorph pt.toHomeomorph, ?_⟩
  ext x
  obtain ⟨y, rfl⟩ := pt.surjective x
  exact pull_apply h y

private theorem local_word (w : List (V × TargetReconstruction.Test))
    (hw : ∀ p ∈ w, HasCompactSupport p.2) :
    e fr hF hr (F.word w ⟨F.vacuum, hF.vacuum_mem⟩) ∈ K.localVectors := by
  apply Submodule.subset_span
  induction w with
  | nil => exact ⟨[], by simp, (vacuum_e fr hF hr).symm⟩
  | cons p w ih =>
    obtain ⟨h, hh, he⟩ := compact_pull p.2 (hw p List.mem_cons_self)
    obtain ⟨l, hl, eq⟩ := ih (fun q hq => hw q (List.mem_cons_of_mem _ hq))
    refine ⟨(fr.q p.1, h) :: l, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hh
      · exact hl q hq
    · simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
      rw [← eq, field_e, he]
      rfl

include fr hF hr in
private theorem fields : Fields K := by
  obtain ⟨E, hE, hb, ha⟩ := hr.bounds
  have en := energy_norm fr hF hr E hE
  constructor
  · rw [fr.vacuum, fr.i.norm_map, hF.vacuum_unit]
  · intro x
    rw [fr.vacuum, fr.trans, hF.vacuum_invariant]
  · intro v
    obtain ⟨v, rfl⟩ := fr.surjective v
    obtain ⟨M, hM⟩ := hb v
    refine ⟨M, fun k => ?_⟩
    obtain ⟨C, s, hs⟩ := hM k
    obtain ⟨D, t, ht⟩ := pull_bound s C
    refine ⟨D, t, fun h ψ => ?_⟩
    obtain ⟨ψ, rfl⟩ := (e fr hF hr).surjective ψ
    rw [field_e, en, en]
    exact (hs (pull h) ψ).trans (mul_le_mul_of_nonneg_right (ht h) (norm_nonneg _))
  · intro v h h' hh ψ χ
    obtain ⟨v, rfl⟩ := fr.surjective v
    obtain ⟨ψ, rfl⟩ := (e fr hF hr).surjective ψ
    obtain ⟨χ, rfl⟩ := (e fr hF hr).surjective χ
    rw [fr.star, field_e, field_e, inner_e, inner_e]
    have a := hF.adjoint v (pull h) (pull h') ψ χ (fun x => hh (pt.symm x))
    apply_fun conj at a
    simp only [inner_conj_symm] at a
    exact a
  · intro v y h h' hh ψ
    obtain ⟨v, rfl⟩ := fr.surjective v
    obtain ⟨ψ, rfl⟩ := (e fr hF hr).surjective ψ
    let χ : F.domain := ⟨F.poincare (point y) 1 ψ, hF.poincare_domain _ _ _ ψ.2⟩
    have shift : (⟨K.U.trans y (e fr hF hr ψ), PoincareRep.trans_mem (e fr hF hr ψ).2 y⟩ : K.U.smooth) = e fr hF hr χ :=
      Subtype.ext (fr.trans y ψ)
    rw [shift, field_e, field_e, e_coe, e_coe, fr.trans]
    have a : TargetReconstruction.IsConj 1 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    have b := hF.covariant (point y) 1 1 v (pull h) (pull h') ψ χ a (by
      intro x
      obtain ⟨z, rfl⟩ := pt.surjective x
      rw [pt_apply, ← point_lorentz, Lorentz.lorentz_one]
      change pull h' (pt y + pt z) = _
      rw [← map_add, pt_apply, pull_apply, pull_apply, add_comm, hh]) rfl
    change F.poincare (point y) 1 (F.field v (pull h) ψ) = F.field (o.rot 1 v) (pull h') χ at b
    rw [map_one, Module.End.one_apply] at b
    exact congrArg fr.i b
  · intro ψ k ε hε
    obtain ⟨ψ, rfl⟩ := (e fr hF hr).surjective ψ
    obtain ⟨χ, hχ, hdist⟩ := ha ⟨F.vacuum, hF.vacuum_mem⟩ rfl ψ k ε hε
    have hlocal : χ ∈ K.localVectors.comap (e fr hF hr).toLinearMap := by
      refine Submodule.span_le.mpr ?_ hχ
      rintro _ ⟨w, hw, rfl⟩
      exact local_word fr hF hr w hw
    refine ⟨e fr hF hr χ, hlocal, ?_⟩
    rw [← map_sub, en]
    exact hdist

private theorem spacelike_pull {f g : GoT.Test} (h : Spacelike f g) :
    ∀ x ∈ tsupport (pull f), ∀ y ∈ tsupport (pull g), Paper.lorentzForm (x-y) (x-y) < 0 := by
  have support (k : GoT.Test) (x : E4) (hx : pt x ∈ tsupport (pull k)) : x ∈ tsupport k := by
    have a : pt.symm (pt x) ∈ tsupport k := tsupport_comp_subset_preimage k pt.symm.continuous hx
    rwa [pt.symm_apply_apply] at a
  intro x hx y hy
  obtain ⟨x, rfl⟩ := pt.surjective x
  obtain ⟨y, rfl⟩ := pt.surjective y
  have a := h x (support f x hx) y (support g y hy)
  simp only [pt_apply]
  simp [Paper.lorentzForm, Paper.metric, Fin.sum_univ_four, point, spaceSq, Fin.sum_univ_three] at a ⊢
  linarith

private theorem parity_twice (o : Ops V) (v : V) : o.par (o.par v) = v := by
  rw [Ops.par, ← Module.End.mul_apply, ← map_mul]
  have a : ((-1, -1) : SL2 × SL2) * (-1, -1) = 1 := by ext <;> simp
  rw [a, map_one, Module.End.one_apply]

private theorem even_rep (v : K.L) (hv : K.par v = v) : ∃ w, fr.q w = v ∧ o.par w = w := by
  obtain ⟨v, rfl⟩ := fr.surjective v
  have a : fr.q (o.par v) = fr.q v := (fr.rot (-1, -1) v).symm.trans hv
  refine ⟨(2 : ℂ)⁻¹ • (v + o.par v), ?_, ?_⟩
  · rw [map_smul, map_add, a, ← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]
  · rw [map_smul, map_add, parity_twice, add_comm]

private theorem odd_rep (v : K.L) (hv : K.par v = -v) : ∃ w, fr.q w = v ∧ o.par w = -w := by
  obtain ⟨v, rfl⟩ := fr.surjective v
  have a : fr.q (o.par v) = -fr.q v := (fr.rot (-1, -1) v).symm.trans hv
  refine ⟨(2 : ℂ)⁻¹ • (v - o.par v), ?_, ?_⟩
  · rw [map_smul, map_sub, a, sub_neg_eq_add, ← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]
  · rw [map_smul, map_sub, parity_twice, ← smul_neg, neg_sub]

include fr hF hr in
private theorem locality : Locality K := by
  constructor
  · intro v w hv f g h
    obtain ⟨v, rfl, pv⟩ := even_rep fr v hv
    obtain ⟨w, rfl⟩ := fr.surjective w
    refine LinearMap.ext fun ψ => ?_
    obtain ⟨ψ, rfl⟩ := (e fr hF hr).surjective ψ
    simp only [Module.End.mul_apply, field_e, hF.local_even v w _ _ (spacelike_pull h) pv]
  · intro v w hv hw f g h
    obtain ⟨v, rfl, pv⟩ := odd_rep fr v hv
    obtain ⟨w, rfl, pw⟩ := odd_rep fr w hw
    refine LinearMap.ext fun ψ => ?_
    obtain ⟨ψ, rfl⟩ := (e fr hF hr).surjective ψ
    simp only [LinearMap.neg_apply, Module.End.mul_apply, field_e, hF.local_odd v w _ _ (spacelike_pull h) pv pw, map_neg]

private theorem lorentz_point (p x : E4) :
    Paper.lorentzForm (point p) (point x) =
      x 0 * p 0 - ∑ k : Fin 3, x k.succ * p k.succ := by
  simp [Paper.lorentzForm, Paper.metric, point, Fin.sum_univ_four, Fin.sum_univ_three]
  ring

private theorem spectrum_rep (hF : Wightman o F) : (rep hF).SpectrumIn forwardCone := by
  intro f hf v
  have hz : ∀ p : Space, 0 ≤ p 3 → 0 ≤ Paper.lorentzForm p p →
      ∫ a : Space, cexp (I * Paper.lorentzForm p a) * pull f a = 0 := by
    intro p hp hpp
    obtain ⟨q, rfl⟩ := pt.surjective p
    rw [pt_apply, lorentz_point] at hpp
    have hq : q ∈ forwardCone := by
      refine ⟨hp, ?_⟩
      simpa only [spaceSq, pow_two] using sub_nonneg.mp hpp
    have hzero : PoincareRep.symbol f q = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => Set.disjoint_left.mp hf h hq
    rw [← pt.measurePreserving.integral_comp pt.toHomeomorph.measurableEmbedding]
    simp only [pt_apply, pull_apply, lorentz_point]
    simpa only [PoincareRep.symbol, mul_comm (f _)] using hzero
  have h := hF.spectrum (pull f) hz v
  rw [← pt.measurePreserving.integral_comp pt.toHomeomorph.measurableEmbedding] at h
  simp only [pt_apply, pull_apply] at h
  exact h

include fr hF in
private theorem spectrum : K.U.SpectrumIn forwardCone := by
  intro f hf v
  obtain ⟨ψ, rfl⟩ := fr.i.surjective v
  simp only [fr.trans, ← map_smul fr.i]
  exact (fr.i.toContinuousLinearEquiv.integral_comp_comm (fun x => f x • (rep hF).trans x ψ)).trans
    (by rw [spectrum_rep hF f hf ψ, map_zero])

/-- Every frame of a regular Wightman theory with graded labels satisfies the label and operator laws. -/
theorem lawsNode : GapAverage.LawsNode := by
  rintro V _ _ o j d δ δstar N F K hF hr hg ⟨fr⟩
  obtain ⟨hs, hr'⟩ := labels fr hg
  exact ⟨hs, hr', fields fr hF hr, locality fr hF hr, spectrum fr hF⟩

end GapAverage.Frames
