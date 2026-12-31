import GapFromTarget.Dictionary.Data

/-!
# Energy bounds and density
-/

noncomputable section
open Complex MeasureTheory Filter Matrix GoT GoT.Theory
open Paper (Space Field IsChargeSequence)
open TargetReconstruction (Ops Wightman Regular ChargeLaws TargetLabels unit current)
open LatticeGap LatticeDag.Action
open scoped Topology InnerProductSpace SchwartzMap ContDiff ComplexConjugate

namespace GapFromTarget.Dictionary.Sector

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {d : Fin 4 → V →ₗ[ℂ] V} {δ δstar : Fin 2 → V →ₗ[ℂ] V} {F : TargetReconstruction.Theory V}
  (S : Sector o d δ δstar F) (j : (Field → ℂ) →ₗ[ℂ] V) (N : Names V)

private theorem energy_apply (E : Module.End ℂ F.domain)
    (hE : ∀ ψ : F.domain, (E ψ : F.H) = ψ + F.momentum 3 ψ)
    (k : ℕ) (ψ : F.domain) :
    (rep S.wightman).energy k (S.e ψ) = S.e ((E ^ k) ψ) := by
  unfold PoincareRep.energy
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ' E, Module.End.mul_apply, Module.End.mul_apply, ih]
    apply Subtype.ext
    change ((E ^ k) ψ : F.H) + ((rep S.wightman).P 0 (S.e ((E ^ k) ψ)) : F.H) =
      (E ((E ^ k) ψ) : F.H)
    exact (congrArg (fun x : F.H => ((E ^ k) ψ : F.H) + x)
      (momentum S.wightman S.regular 0 ((E ^ k) ψ))).trans (hE _).symm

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

theorem field_bound (v : (S.theory j N).L) : ∃ M : ℕ, ∀ k, ∃ (C : ℝ) (s : Finset (ℕ × ℕ)), ∀ (h : GoT.Test) (ψ : (S.theory j N).U.smooth),
    ‖((S.theory j N).U.energy k ((S.theory j N).field v h ψ) : (S.theory j N).H)‖ ≤
      C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h * ‖((S.theory j N).U.energy (k + M) ψ : (S.theory j N).H)‖ := by
  obtain ⟨v, rfl⟩ := S.null.mkQ_surjective v
  obtain ⟨E, hE, hb, _⟩ := S.regular.bounds
  obtain ⟨M, hM⟩ := hb v
  refine ⟨M, fun k => ?_⟩
  obtain ⟨C, s, hs⟩ := hM k
  obtain ⟨D, t, ht⟩ := pull_bound s C
  refine ⟨D, t, fun h ψ => ?_⟩
  obtain ⟨ψ, rfl⟩ := S.e.surjective ψ
  change ‖((rep S.wightman).energy k ((S.theory j N).field (S.null.mkQ v) h (S.e ψ)) : F.H)‖ ≤
    D * t.sup (schwartzSeminormFamily ℂ E4 ℂ) h * ‖((rep S.wightman).energy (k + M) (S.e ψ) : F.H)‖
  rw [S.field_apply j N v h ψ, S.energy_apply E hE, S.energy_apply E hE]
  exact (hs (pull h) ψ).trans (mul_le_mul_of_nonneg_right (ht h) (norm_nonneg _))

private theorem compact_pull (f : TargetReconstruction.Test) (hf : HasCompactSupport f) :
    ∃ h : GoT.Test, HasCompactSupport h ∧ pull h = f := by
  let h := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ pt.toContinuousLinearEquiv f
  refine ⟨h, hf.comp_homeomorph pt.toHomeomorph, ?_⟩
  ext x
  obtain ⟨y, rfl⟩ := pt.surjective x
  exact pull_apply h y

private theorem local_word (w : List (V × TargetReconstruction.Test))
    (hw : ∀ p ∈ w, HasCompactSupport p.2) :
    S.e (F.word w ⟨F.vacuum, S.wightman.vacuum_mem⟩) ∈ (S.theory j N).localVectors := by
  apply Submodule.subset_span
  induction w with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons p w ih =>
    obtain ⟨h, hh, he⟩ := compact_pull p.2 (hw p List.mem_cons_self)
    obtain ⟨l, hl, eq⟩ := ih (fun q hq => hw q (List.mem_cons_of_mem _ hq))
    refine ⟨(S.null.mkQ p.1, h) :: l, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hh
      · exact hl q hq
    · simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
      rw [← eq, S.field_apply, he]
      rfl

theorem dense : LocalCore.Total (S.theory j N).U (S.theory j N).localVectors := by
  have hd : Dense (F.domain : Set F.H) := by
    refine S.wightman.cyclic.mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨w, rfl⟩
    exact Subtype.property _
  obtain ⟨E, _, _, ha⟩ := S.regular.bounds
  apply Dense.of_closure
  refine hd.mono ?_
  intro ψ hψ
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨χ, hχ, hdist⟩ := ha ⟨F.vacuum, S.wightman.vacuum_mem⟩ rfl ⟨ψ, hψ⟩ 0 ε hε
  have hlocal : χ ∈ (S.theory j N).localVectors.comap S.e.toLinearMap := by
    refine Submodule.span_le.mpr ?_ hχ
    rintro _ ⟨w, hw, rfl⟩
    exact S.local_word j N w hw
  refine ⟨(χ : F.H), ⟨S.e χ, hlocal, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  rw [pow_zero] at hdist
  exact hdist
end GapFromTarget.Dictionary.Sector
