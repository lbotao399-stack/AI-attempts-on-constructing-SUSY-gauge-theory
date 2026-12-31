import ChargeLimit.CoreOrbit

/-! Characterize the domain directly by real-time smoothness.
On it every real axis orbit is smooth. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t r : ℝ}
variable {A B T U : D →ₗ[ℂ] D} {x y : D}
open Complex Physical Flux
variable {q : Action D} {χ : Fin 3} {i : Fin 2}

variable {C : Carrier G} {u v w z : C.H}
namespace Evolution
variable (V : Evolution C S) (b : Gaps.Calculus G S q χ) (p : Gaps.MatesOn G S q ⊤)
variable {μ : Fin 4}
include V b p

open scoped ContDiff

lemma differentiates (h : Linked C (q.lower μ) u v) :
    deriv (V.orbit μ u) = fun r => I • V.orbit μ v r :=
  funext fun r => (V.orbit_derivative b p h r).deriv

theorem smooth_axis (μ : Fin 4) (hu : u ∈ C.smooth (q.lower 3)) :
    ContDiff ℝ ∞ (V.orbit μ u) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing u with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact (V.full.continuous u).comp (continuous_id.smul continuous_const)
  | succ n ih =>
    obtain ⟨v,hv,h⟩ := (Gaps.Expression.lower b.built μ).invariant b p hu
    rw [Nat.cast_succ,contDiff_succ_iff_deriv,V.differentiates b p h]
    exact ⟨fun r => (V.orbit_derivative b p h r).differentiableAt,by simp,
      (ih hv).const_smul I⟩

theorem from_axis (μ : Fin 4) (h : ContDiff ℝ ∞ (V.orbit μ u)) :
    u ∈ C.smooth (q.lower μ) := by
  let f : C.H → C.H := fun z => -I • deriv (V.orbit μ z) 0
  have hs (z : C.H) (hz : ContDiff ℝ ∞ (V.orbit μ z)) :
      Linked C (q.lower μ) z (f z) ∧ ContDiff ℝ ∞ (V.orbit μ (f z)) := by
    have h1 : Linked C (q.lower μ) z (f z) := by
      rw [V.linked_generator b p,show I • f z = deriv (V.orbit μ z) 0 by
        unfold f; rw [smul_smul,mul_neg,I_mul_I,neg_neg,one_smul]]
      exact (hz.differentiable (by simp) 0).hasDerivAt
    refine ⟨h1,?_⟩
    have hd : ContDiff ℝ ∞ (deriv (V.orbit μ z)) :=
      ((contDiff_succ_iff_deriv (n := ∞) (f := V.orbit μ z)).mp (by simpa using hz)).2.2
    have he := hd.const_smul (-I)
    simpa only [V.differentiates b p h1,smul_smul,neg_mul,I_mul_I,neg_neg,one_smul] using he
  have hi (n : ℕ) : ContDiff ℝ ∞ (V.orbit μ (f^[n] u)) := by
    induction n with
    | zero => exact h
    | succ n ih => rw [Function.iterate_succ_apply']; exact (hs _ ih).2
  refine ⟨fun n => f^[n] u,rfl,fun n => ?_⟩
  dsimp only
  rw [Function.iterate_succ_apply']
  exact (hs _ (hi n)).1

theorem smooth_iff (u : C.H) :
    u ∈ C.smooth (q.lower 3) ↔ ContDiff ℝ ∞ (V.orbit 3 u) :=
  ⟨V.smooth_axis b p 3,V.from_axis b p 3⟩

end Evolution
end ChargeLimit.Heat
