import TargetReconstruction.VacuumSectors.Nodes
import TargetReconstruction.VacuumSectors.FromWightmanData
import TargetReconstruction.Reconstruction.Regular
import TargetReconstruction.Reconstruction.Cone
import GoT.Lib.Move

namespace TargetReconstruction.Donor.Back
open MeasureTheory Filter Complex Matrix Paper GoT LatticeGap
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

/-- A continuous change of coordinates on Schwartz functions controls finite families of seminorms. -/
private theorem unpull_bound (s : Finset (ℕ × ℕ)) :
    ∃ (D : ℝ) (t : Finset (ℕ × ℕ)), ∀ f : GoT.Test,
      s.sup (schwartzSeminormFamily ℂ Space ℂ) (unpull f) ≤ D * t.sup (schwartzSeminormFamily ℂ E4 ℂ) f := by
  let M : GoT.Test →L[ℂ] TargetReconstruction.Test :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ toOld.toContinuousLinearEquiv
  have c : Continuous ⇑(s.sup (schwartzSeminormFamily ℂ Space ℂ)) :=
    Seminorm.continuous_finsetSup fun i _ => (schwartz_withSeminorms ℂ Space ℂ).continuous_seminorm i
  obtain ⟨t, D, _, h⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ E4 ℂ)
    ((s.sup (schwartzSeminormFamily ℂ Space ℂ)).comp M.toLinearMap) (c.comp M.continuous)
  exact ⟨D, t, fun f => h f⟩

/-- Spacelike supports remain spacelike after transport to target coordinates. -/
private theorem sep {f g : GoT.Test} (h : Spacelike f g) :
    ∀ x ∈ tsupport (unpull f), ∀ y ∈ tsupport (unpull g), lorentzForm (x-y) (x-y) < 0 := by
  intro x hx y hy
  have hx' : toOld x ∈ tsupport f := tsupport_comp_subset_preimage f toOld.continuous hx
  have hy' : toOld y ∈ tsupport g := tsupport_comp_subset_preimage g toOld.continuous hy
  change lorentzForm (x-y : Space) (x-y : Space) < 0
  rw [lorentzForm_self_toOld (x-y), map_sub, sub_neg]
  exact h _ hx' _ hy'

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : TargetReconstruction.Ops V}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : PoincareRep H} {Ω : U.smooth}
  {φ : V →ₗ[ℂ] GoT.Test →ₗ[ℂ] Module.End ℂ U.smooth}
  {W : ∀ k : ℕ, (Fin k → V) → (Fin k → Fin 4 → ℂ) → ℂ}

/-- Disjoint support implies pointwise vanishing of the symbol on the forward cone. -/
theorem spectrum (h : Wightman o (new U Ω φ W)) : U.SpectrumIn GoT.forwardCone := by
  intro f hf ψ
  have e := h.spectrum (unpull f) (fun p hp hq => by
    rw [← symbol_pull, pull_unpull]
    rw [lorentzForm_self_toOld] at hq
    exact image_eq_zero_of_notMem_tsupport (fun hm => Set.disjoint_left.mp hf hm
      ⟨hp, sub_nonneg.mp hq⟩)) ψ
  rw [← integral_toOld]
  simp only [new, map_one] at e
  exact e

/-- The time generator is the derivative of the orbit in the donor time direction. -/
private theorem energy_eq (E : Module.End ℂ U.smooth)
    (he : ∀ ψ : U.smooth, (E ψ : H) = (ψ : H) + (show H from (new U Ω φ W).momentum 3 (ψ : H))) :
    E = 1 + U.P 0 := by
  ext ψ
  let e : E4 := EuclideanSpace.single 0 1
  have d : HasDerivAt (fun t : ℝ => t • e) e 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const e
  have g := GoT.Energy.gen_hasFDerivAt U ψ
  rw [show (0 : E4) = (0 : ℝ) • e by simp] at g
  have k := g.comp_hasDerivAt (0 : ℝ) d
  rw [zero_smul] at k
  rw [he ψ]
  simp only [TargetReconstruction.Theory.momentum, new, map_one, map_smul, toOld_time]
  change (ψ : H) + -I • deriv (fun t : ℝ => U.trans (t • e) ψ) 0 = _
  rw [show deriv (fun t : ℝ => U.trans (t • e) ψ) 0 = (U.gen e ψ : H) from k.deriv]
  rfl

/-- Compact target words are local donor vectors. -/
private theorem compact_words (o : TargetReconstruction.Ops V)
    (U : PoincareRep H) (Ω : U.smooth) (φ : V →ₗ[ℂ] GoT.Test →ₗ[ℂ] Module.End ℂ U.smooth)
    (W : ∀ k : ℕ, (Fin k → V) → (Fin k → Fin 4 → ℂ) → ℂ) :
    Submodule.span ℂ {χ : U.smooth | ∃ w : List (V × TargetReconstruction.Test),
      (∀ e ∈ w, HasCompactSupport e.2) ∧ χ = (new U Ω φ W).word w Ω} ≤ (plain o U Ω φ).localVectors := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w, hw, rfl⟩
  refine Submodule.subset_span ⟨w.map fun e => (e.1, pull e.2), ?_, ?_⟩
  · intro e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    exact (hw p hp).comp_homeomorph toOld.symm.toHomeomorph
  · rw [← word_unpull U Ω φ W, List.map_map]
    have eq : (fun e : V × TargetReconstruction.Test => (e.1, unpull (pull e.2))) = id := by
      funext e
      exact Prod.ext rfl (SchwartzMap.ext fun x => pull_toOld e.2 x)
    simp only [Function.comp_def, eq, List.map_id]


/-- The energy bounds and the compact word approximation give the donor field axioms. -/
theorem fields (h : Wightman o (new U Ω φ W)) (r : Regular (new U Ω φ W)) :
    Fields (plain o U Ω φ) := by
  obtain ⟨E, he, b, c⟩ := r.bounds
  have e := energy_eq (Ω := Ω) (φ := φ) (W := W) E he
  subst E
  refine ⟨h.vacuum_unit, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have a := h.vacuum_invariant (toOld.symm x) 1
    simp only [new, map_one, toOld.apply_symm_apply] at a
    exact a
  · intro v
    obtain ⟨N, hN⟩ := b v
    refine ⟨N, fun n => ?_⟩
    obtain ⟨C, s, hs⟩ := hN n
    obtain ⟨D, t, ht⟩ := unpull_bound s
    refine ⟨|C| * D, t, fun f ψ => ?_⟩
    have b' := hs (unpull f) ψ
    simp only [new, pull_unpull] at b'
    refine b'.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [mul_assoc]
    exact mul_le_mul (le_abs_self C) (ht f) (apply_nonneg _ _) (abs_nonneg _)
  · intro v f g hg ψ χ
    have a := congrArg (conj : ℂ → ℂ) (h.adjoint v (unpull f) (unpull g) ψ χ (fun x => hg (toOld x)))
    rw [inner_conj_symm, inner_conj_symm] at a
    simp only [new, pull_unpull] at a
    exact a
  · intro v y f g hg ψ
    have a := h.covariant (toOld.symm y) 1 1 v (unpull f) (unpull g) ψ
      ⟨U.trans y ψ, PoincareRep.trans_mem ψ.2 y⟩ (by simp [IsConj]) (by
        intro x
        change g (toOld _) = f (toOld x)
        rw [lor_one, map_add, toOld.apply_symm_apply, add_comm, hg])
      (by simp [new]; rfl)
    have rot : o.rot (1, 1) = 1 := map_one o.rot
    simp only [new, map_one, pull_unpull, toOld.apply_symm_apply, rot, Module.End.one_apply] at a
    exact a
  · intro ψ n s hs
    obtain ⟨χ, hχ, eχ⟩ := c Ω rfl ψ n s hs
    exact ⟨χ, compact_words o U Ω φ W hχ, eχ⟩

/-- Density of the smooth domain and the energy estimate of order zero give totality. -/
theorem total (h : Wightman o (new U Ω φ W)) (f : Fields (plain o U Ω φ)) :
    LocalCore.Total U (plain o U Ω φ).localVectors := by
  refine dense_closure.mp (h.cyclic.mono fun w hw => ?_)
  have hs : w ∈ U.smooth := Submodule.span_le.mpr (by
    rintro _ ⟨l, rfl⟩
    exact ((new U Ω φ W).word l Ω).2) hw
  refine Metric.mem_closure_iff.mpr fun s s0 => ?_
  obtain ⟨u, hu, e⟩ := f.cyclic ⟨w, hs⟩ 0 s s0
  exact ⟨u, ⟨u, hu, rfl⟩, by rw [dist_eq_norm]; simpa only [PoincareRep.energy, pow_zero, Module.End.one_apply] using! e⟩

/-- The remaining Lorentz and locality clauses follow by transforming the test functions. -/
theorem old (h : Wightman o (new U Ω φ W)) (f : Fields (plain o U Ω φ))
    (c : ∀ k v, LatticeGap.Continues (plain o U Ω φ) v (W k v)) : Old o U Ω φ W := by
  refine ⟨f, spectrum h, ?_, ?_, ?_, ?_, c, total h f⟩
  · intro A
    have e := h.vacuum_invariant 0 A
    change U.trans (toOld 0) (U.lor A Ω) = Ω at e
    rwa [map_zero, GoT.Move.trans_zero] at e
  · intro v A B p q hc hp ψ
    have e := h.covariant 0 A B v (unpull p) (unpull q) ψ
      ⟨U.lor A ψ, PoincareRep.lor_mem ψ.2 A⟩ hc (by
        intro x
        change q (toOld _) = p (toOld x)
        rw [zero_add, toOld_lorentz, hp]) (by
          change U.trans (toOld 0) (U.lor A ψ) = _
          rw [map_zero, GoT.Move.trans_zero])
    simp only [new, pull_unpull, map_zero] at e
    exact (GoT.Move.trans_zero U (U.lor A (φ v p ψ))).symm.trans e
  · intro v w p q hs hv
    apply LinearMap.ext
    intro ψ
    have e := h.local_even v w (unpull p) (unpull q) (sep hs) hv ψ
    simp only [new, pull_unpull] at e
    exact e
  · intro v w p q hs hv hw
    apply LinearMap.ext
    intro ψ
    have e := h.local_odd v w (unpull p) (unpull q) (sep hs) hv hw ψ
    simp only [new, pull_unpull] at e
    exact e

end
end TargetReconstruction.Donor.Back
