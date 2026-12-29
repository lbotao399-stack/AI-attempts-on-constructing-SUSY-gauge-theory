import WinningSlot

/-!
# Uniform graph estimate for an arbitrary fixed ordered word
-/
noncomputable section
open Filter GoT
open scoped Filter
namespace LocalCharge
variable {I : Type} {T : Theory} {f : Filter I} {p : ℝ} {R : ℕ → ℝ}

variable {κ : Type} [DecidableEq κ] {g : ℕ → Test} {s S : Finset κ} {j : κ}
  {σ : I → κ → ℕ} {w : List κ} {A G : κ → Family I T.U.smooth}

theorem ordered_small (h : Inputs T p R g) (a : Layout T g A G w σ S)
    (nd : w.Nodup) (ne : S.Nonempty)
    (diff : ∀ᶠ i in f, Set.InjOn (σ i) (S : Set κ))
    (grow : ∀ j ∈ S, Tendsto (fun i => σ i j) f atTop) :
    (graph T).Small f (fun _ => 1) (target p R S ne σ)
      (fun i => run A G S w T.Ω i - run A G ∅ w T.Ω i) := by
  apply exchange nd diff
  · exact Eventually.of_forall fun i =>
      (weight_pos (zero_lt_one.trans_le (h.schedule.one _)) p).le
  exact fun s sub j hj => win_step h a ne (grow j (sub hj)) sub hj

theorem ordered_bound (h : Inputs T p R g) (a : Layout T g A G w σ S)
    (nd : w.Nodup) (ne : S.Nonempty)
    (diff : ∀ᶠ i in f, Set.InjOn (σ i) (S : Set κ))
    (grow : ∀ j ∈ S, Tendsto (fun i => σ i j) f atTop) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in f,
      (graph T).p k (run A G S w T.Ω i - run A G ∅ w T.Ω i) ≤
        C * weight p (R (leastIndex S ne σ i)) := by
  obtain ⟨C, hc, bound⟩ := ordered_small h a nd ne diff grow k 0
  exact ⟨C, hc, by simpa only [target, pow_zero, one_mul] using bound⟩

theorem ordered_limit (h : Inputs T p R g) (a : Layout T g A G w σ S)
    (nd : w.Nodup) (ne : S.Nonempty)
    (diff : ∀ᶠ i in f, Set.InjOn (σ i) (S : Set κ))
    (grow : ∀ j ∈ S, Tendsto (fun i => σ i j) f atTop) (k : ℕ) :
    Tendsto (fun i => (graph T).p k
      (run A G S w T.Ω i - run A G ∅ w T.Ω i)) f (nhds 0) :=
  (ordered_small h a nd ne diff grow).limit
    (vanish_weight h.schedule.exponent (h.schedule.grow.comp (least_grows ne grow))) k

#print axioms LocalCharge.ordered_small
#print axioms LocalCharge.ordered_bound
#print axioms LocalCharge.ordered_limit
end LocalCharge
