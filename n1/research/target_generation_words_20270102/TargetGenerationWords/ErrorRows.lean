import TargetGenerationWords.Observed

/-! At the raw level the coefficients are fixed before both selections. Test the entire error, including the two cross terms, in one common matrix. -/

namespace TargetGenerationWords
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetProductBridge
open TargetBareDifferences (moves lifts choose_pair action move_lift)
open scoped SchwartzMap ContDiff
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
  {ref : (Field → ℂ) →ₗ[ℂ] Bare} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : X.R →ₗ[ℂ] V}
variable {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ} {W' : Word V → ℂ}
open TargetReconstruction.Periodic TargetReconstruction.Periodic.Energy
open TargetReconstruction.Periodic.WordN
open scoped ComplexConjugate
variable {σ : V → X.R} {o : Ops V} {d : ℕ → ℝ} {T : ℕ → Word V → ℂ}
variable {A : ℕ → Set V} {f : Test} {U : Set Space} {v : V}
def cutoffEstimate (X : RawArray p N Z) (c : SU2 → ℝ) (β : ℕ → ℕ → ℝ)
    (φ ψ : ℕ → ℕ) (σ : V → X.R) (A : ℕ → Set V) : Prop :=
  ∀ k ≥ 10, ∀ v ∈ A k, ∀ (f : Test) (U : Set Space), HasCompactSupport f →
    IsOpen U → IsCompact (closure U) → above U → tsupport f ⊆ U →
    ∀ L : List (Word V), (∀ w ∈ L, usable A U w) →
      ∃ (C : ℝ) (r : ℕ → ℝ), 0 ≤ C ∧ Tendsto r atTop atTop ∧
        ∀ᶠ q in atTop, ∃ E : SumOf V, (∀ t ∈ E, Inside (lowerSpan A k) U t.2 ∧
          t.2.length ≤ 4) ∧ observed L
            (fun w => finiteGram X c β φ ψ σ (error (v,f) E w))
            ((C * r q ^ (-(4/5 : ℝ))) ^ 2)

theorem error_future (ab : above U) (cf : HasCompactSupport f) (sub : tsupport f ⊆ U)
    {M : Submodule ℂ V} {E : SumOf V} (e : ∀ t ∈ E, Inside M U t.2 ∧ t.2.length ≤ 4)
    {w : Word V} (b : usable A U w) : ∀ t ∈ error (v,f) E w, future t.2 := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl|ht
  · exact inside_future ab b.1.1 b.1.2 (single (M := ⊤) (v := v) cf sub Submodule.mem_top)
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  exact inside_future ab b.1.1 b.1.2 (e u hu).1

theorem cutoff_iff
    (h : PeriodicLaws o d T) (l : Limits T W')
    (hp : Tendsto (fun m => p (ψ m)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (r : ∀ v, π (σ v) = v) (st : ∀ x, π (X.θ • x) = o.star (π x))
    (hl : ∀ w : Word X.R, Disjoined w → W' (w.map fun e => (π e.1,e.2)) = W w) :
    cutoffEstimate X c β φ ψ σ A ↔ original W' (thetaPlus o) A := by
  constructor
  · intro g k hk x hx f U cf op cp ab sub L u
    obtain ⟨C,s,cn,t,a⟩ := g k hk x hx f U cf op cp ab sub L u
    refine ⟨C,s,t,?_⟩
    filter_upwards [a,t.eventually (eventually_gt_atTop 0)] with q gq sq
    obtain ⟨E,e,b⟩ := gq
    refine ⟨E,e,?_⟩
    exact (finite_iff h l hp hS hW r st hl (mul_nonneg cn (Real.rpow_nonneg sq.le _))
      (z := fun w => error (x,f) E w)
      (fun w hw => error_future ab cf sub e (u w hw))).mp b
  · intro g k hk x hx f U cf op cp ab sub L u
    obtain ⟨C,s,t,a⟩ := g k hk x hx f U cf op cp ab sub L u
    refine ⟨|C|,s,abs_nonneg _,t,?_⟩
    filter_upwards [a,t.eventually (eventually_gt_atTop 0)] with q gq sq
    obtain ⟨E,e,b⟩ := gq
    refine ⟨E,e,?_⟩
    have nn := Real.rpow_nonneg sq.le (-(4/5 : ℝ))
    exact (finite_iff h l hp hS hW r st hl (mul_nonneg (abs_nonneg C) nn)
      (z := fun w => error (x,f) E w)
      (fun w hw => error_future ab cf sub e (u w hw))).mpr fun w hw =>
        (b w hw).trans (mul_le_mul_of_nonneg_right (le_abs_self _) nn)

end
end TargetGenerationWords

#print axioms TargetGenerationWords.cutoffEstimate
#print axioms TargetGenerationWords.error_future
#print axioms TargetGenerationWords.cutoff_iff
