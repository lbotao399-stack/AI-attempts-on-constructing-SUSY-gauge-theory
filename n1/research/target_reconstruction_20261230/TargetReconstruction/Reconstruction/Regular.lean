import TargetReconstruction.Reconstruction.Nodes
import TargetReconstruction.Reconstruction.Coordinates
import TargetReconstruction.Reconstruction.Cyclic
import GoT.Lib.Energy

namespace TargetReconstruction.Donor
open MeasureTheory Filter Complex Matrix Paper GoT LatticeGap
open scoped Topology ContDiff SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section


/-- A finite family of Schwartz seminorms after pullback is bounded by one before pullback. -/
private theorem pull_bound (s : Finset (ℕ × ℕ)) :
    ∃ (D : ℝ) (t : Finset (ℕ × ℕ)), ∀ f : TargetReconstruction.Test,
      s.sup (schwartzSeminormFamily ℂ E4 ℂ) (pull f) ≤ D * t.sup (schwartzSeminormFamily ℂ Space ℂ) f := by
  let M : TargetReconstruction.Test →L[ℂ] GoT.Test :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ toOld.symm.toContinuousLinearEquiv
  have c : Continuous ⇑(s.sup (schwartzSeminormFamily ℂ E4 ℂ)) :=
    Seminorm.continuous_finsetSup fun i _ => (schwartz_withSeminorms ℂ E4 ℂ).continuous_seminorm i
  obtain ⟨t, D, _, h⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ Space ℂ)
    ((s.sup (schwartzSeminormFamily ℂ E4 ℂ)).comp M.toLinearMap) (c.comp M.continuous)
  exact ⟨D, t, fun f => h f⟩

/-- The target time axis is sent to the donor time axis. -/
theorem toOld_time : toOld (EuclideanSpace.single 3 1) = EuclideanSpace.single 0 1 := by
  ext μ
  fin_cases μ <;> simp

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H) (Ω : U.smooth)
  (φ : V →ₗ[ℂ] GoT.Test →ₗ[ℂ] Module.End ℂ U.smooth)
  (W : ∀ k : ℕ, (Fin k → V) → (Fin k → Fin 4 → ℂ) → ℂ)

omit [CompleteSpace H] in
/-- A vector has a smooth orbit precisely when it does in donor coordinates. -/
private theorem smooth_iff (ψ : H) :
    ψ ∈ U.smooth ↔ ContDiff ℝ ∞ fun a => U.trans (toOld a) ψ := by
  change (ContDiff ℝ ∞ fun x => U.trans x ψ) ↔ _
  constructor
  · intro h
    exact h.comp toOld.toContinuousLinearEquiv.contDiff
  · intro h
    have c := h.comp toOld.symm.toContinuousLinearEquiv.contDiff
    simpa [Function.comp_def] using c

/-- The time derivative gives the donor Hamiltonian on the common smooth domain. -/
private theorem time_momentum (ψ : U.smooth) :
    (new U Ω φ W).momentum 3 (ψ : H) = (U.P 0 ψ : H) := by
  let e : E4 := EuclideanSpace.single 0 1
  have d : HasDerivAt (fun t : ℝ => t • e) e 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const e
  have g := GoT.Energy.gen_hasFDerivAt U ψ
  rw [show (0 : E4) = (0 : ℝ) • e by simp] at g
  have k := g.comp_hasDerivAt (0 : ℝ) d
  rw [zero_smul] at k
  simp only [TargetReconstruction.Theory.momentum, new, map_one, map_smul, toOld_time]
  change -I • deriv (fun t : ℝ => U.trans (t • e) ψ) 0 = _
  rw [show deriv (fun t : ℝ => U.trans (t • e) ψ) 0 = (U.gen e ψ : H) from k.deriv]
  rfl

/-- The energy estimates and approximation by compactly supported words survive transport. -/
theorem regularCoordinates : RegularCoordinates := by
  intro V _ _ o H _ _ _ U Ω φ W h
  refine ⟨?_, (1 + U.P 0 : Module.End ℂ U.smooth), ?_, ?_, ?_⟩
  · intro ψ
    simp only [new, map_one]
    exact smooth_iff U ψ
  · intro ψ
    rw [time_momentum U Ω φ W ψ]
    rfl
  · intro v
    obtain ⟨N, hN⟩ := h.fields.field_bound v
    refine ⟨N, fun n => ?_⟩
    obtain ⟨C, s, hs⟩ := hN n
    obtain ⟨D, t, ht⟩ := pull_bound s
    refine ⟨|C| * D, t, fun f ψ => ?_⟩
    refine (hs (pull f) ψ).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [mul_assoc]
    exact mul_le_mul (le_abs_self C) (ht f) (apply_nonneg _ _) (abs_nonneg _)
  · intro Ω' hΩ ψ n s hs
    have eq : Ω' = Ω := Subtype.ext hΩ
    subst Ω'
    obtain ⟨χ, hχ, hdist⟩ := h.fields.cyclic ψ n s hs
    exact ⟨χ, localVectors_le_words U Ω φ W o hχ, hdist⟩

end
end TargetReconstruction.Donor

