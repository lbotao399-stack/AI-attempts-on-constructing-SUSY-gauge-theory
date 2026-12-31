import ChargeLimit.Energy
import Mathlib.Tactic.Abel
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
Only the graded commutator converges strongly in this argument. The two
summands need not converge separately. No global charge is an input.
-/
noncomputable section
open Filter
open scoped Topology
namespace ChargeLimit

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
variable {D : Submodule ℂ H} {Λ : Type*}

abbrev Family (Λ : Type*) (D : Type*) [AddCommGroup D] [Module ℂ D] :=
  Λ → ℕ → Module.End ℂ D

def bracket (J A : Module.End ℂ D) (s : ℂ) (Ω : D) :=
  J (A Ω) - s • A (J Ω)

/-- Equality of local actions of two cutoffs. It only compares their
commutators with a single compact approximation, at the indicated radii. -/
def Stable (J : Family Λ D) (P : ℕ → Module.End ℂ D) (s : ℂ) : Prop :=
  ∀ h g : Λ, ∀ᶠ n in atTop, ∀ Ω : D,
    bracket (J h n) (P n) s Ω = bracket (J g n) (P n) s Ω ∧
    bracket (J h n) (P n) s Ω = bracket (J h (n+1)) (P n) s Ω

/-- A sufficient uniform version of the finite plateau law. -/
theorem stable_of_plateau {J : Family Λ D} {P : ℕ → Module.End ℂ D} {s : ℂ}
    (law : ∀ h g : Λ, ∃ C : ℝ, ∀ n i j : ℕ, C * radius n ≤ length i →
      C * radius n ≤ length j → ∀ Ω : D,
        bracket (J h i) (P n) s Ω = bracket (J g j) (P n) s Ω) :
    Stable J P s := by
  intro h g
  obtain ⟨C,hC⟩ := law h g
  obtain ⟨D',hD⟩ := law h h
  filter_upwards [fits C, fits D'] with n hc hd
  intro Ω
  have hn : length n ≤ length (n+1) := by simp [length]
  exact ⟨hC n n n hc hc Ω, hD n n (n+1) hd (hd.trans hn) Ω⟩

theorem Stable.one (J : Family Λ D) : Stable J (fun _ => 1) 1 := by
  intro h g
  exact Eventually.of_forall fun n Ω => by simp [bracket]

/-- The entire finite word follows by Leibniz, with no change to the
cutoffs or to the signs of the individual fields. -/
theorem Stable.mul {J : Family Λ D} {A B : ℕ → Module.End ℂ D} {s t : ℂ}
    (ha : Stable J A s) (hb : Stable J B t) :
    Stable J (fun n => A n * B n) (s*t) := by
  intro h g
  filter_upwards [ha h g, hb h g] with n hA hB
  intro Ω
  have he (L : Module.End ℂ D) :
      bracket L (A n * B n) (s*t) Ω =
      bracket L (A n) s (B n Ω) + s • A n (bracket L (B n) t Ω) := by
    simp only [bracket, Module.End.mul_apply, map_sub, map_smul, smul_sub, mul_smul]
    abel
  constructor
  · rw [he, he (J g n), (hA _).1, (hB _).1]
  · rw [he, he (J h (n+1)), (hA _).2, (hB _).2]

variable {E : Scale D} {J : Family Λ D} {A : Module.End ℂ D} {P : ℕ → Module.End ℂ D}
  {s : ℂ}

theorem bracket_rapid (Ω : D) (s : ℂ) (ha : E.Acts (fun _ => A) P)
    {L : ℕ → Module.End ℂ D} (hl : E.Acts L L) :
    Rapid fun n => ‖(bracket (L n) (P n) s Ω : H) - (bracket (L n) A s Ω : H)‖ := by
  have h := ((hl.mul ha).on_const Ω).sub (((ha.mul hl).on_const Ω).smul s)
  have he (n : ℕ) :
      bracket (L n) (P n) s Ω - bracket (L n) A s Ω =
      (L n (P n Ω) - L n (A Ω)) - s • (P n (L n Ω) - A (L n Ω)) := by
    simp only [bracket, smul_sub]
    abel
  have hz : E.Small (fun n => bracket (L n) (P n) s Ω - bracket (L n) A s Ω) := by
    simp_rw [he]
    exact h
  exact hz.norm

/-- Absolute summability of the norm increments. The *same* P n is used
at n and n+1, preventing a loss on a moving support. -/
theorem bracket_summable (Ω : D) (ha : E.Acts (fun _ => A) P)
    (law : Stable J P s) (h : Λ)
    (hj : E.Acts (J h) (J h))
    (hn : E.Acts (fun n => J h (n+1)) (fun n => J h (n+1))) :
    Summable fun n =>
      dist (bracket (J h n) A s Ω : H) (bracket (J h (n+1)) A s Ω : H) := by
  apply summable_of_eventual (fun _ => dist_nonneg)
    ((bracket_rapid Ω s ha hj).add (bracket_rapid Ω s ha hn))
  filter_upwards [law h h] with n hx
  have he := dist_triangle (bracket (J h n) A s Ω : H) (bracket (J h n) (P n) s Ω : H)
    (bracket (J h (n+1)) A s Ω : H)
  rw [dist_comm _ (bracket (J h n) (P n) s Ω : H), dist_eq_norm (bracket (J h n) (P n) s Ω : H),
      (hx Ω).2, dist_eq_norm (bracket (J h (n+1)) (P n) s Ω : H)] at he
  rw [(hx Ω).2]
  exact he

/-- A common vector, independent of the space and time profiles. -/
theorem bracket_limit [CompleteSpace H] [Nonempty Λ] (Ω : D)
    (ha : E.Acts (fun _ => A) P) (law : Stable J P s)
    (hj : ∀ h, E.Acts (J h) (J h))
    (hn : ∀ h, E.Acts (fun n => J h (n+1)) (fun n => J h (n+1))) :
    ∃ x : H, ∀ h : Λ, Tendsto (fun n => (bracket (J h n) A s Ω : H)) atTop (𝓝 x) := by
  obtain ⟨g⟩ := ‹Nonempty Λ›
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_summable_dist (bracket_summable Ω ha law g (hj g) (hn g)))
  refine ⟨x,fun h => ?_⟩
  have herr (p : Λ) :
      Tendsto (fun n => (bracket (J p n) (P n) s Ω : H) - (bracket (J p n) A s Ω : H))
        atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      ((bracket_rapid Ω s ha (hj p)).vanish fun _ => norm_nonneg _)
  have hg := (herr g).add hx
  simp only [sub_add_cancel, zero_add] at hg
  have hh : Tendsto (fun n => (bracket (J h n) (P n) s Ω : H)) atTop (𝓝 x) :=
    hg.congr' ((law g h).mono fun _ he => congrArg Subtype.val (he Ω).1)
  simpa only [sub_sub_cancel, sub_zero] using hh.sub (herr h)

/-- Closed-subspace membership only needs that the two summands lie in
the physical subspace, even when their norms diverge separately. -/
theorem bracket_mem {K : Submodule ℂ H} (hK : IsClosed (K : Set H))
    {L : ℕ → Module.End ℂ D} {Ω : D} {x : H}
    (hl : Tendsto (fun n => (bracket (L n) A s Ω : H)) atTop (𝓝 x))
    (h₁ : ∀ n, (L n (A Ω) : H) ∈ K) (h₂ : ∀ n, (A (L n Ω) : H) ∈ K) :
    x ∈ K :=
  hK.mem_of_tendsto hl (Eventually.of_forall fun n => K.sub_mem (h₁ n) (K.smul_mem s (h₂ n)))

end ChargeLimit
