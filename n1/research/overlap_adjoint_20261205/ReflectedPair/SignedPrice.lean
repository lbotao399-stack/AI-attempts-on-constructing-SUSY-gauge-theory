import ReflectedPair.GramLimit
import PhysicalSelection.PhysicalPair

/-! The empty and one-field words separate the entire subtraction block.
All cutoff and period comparisons here are on fixed physical tests. -/
noncomputable section
open Filter Topology Set MeasureTheory
open scoped InnerProductSpace
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 2800000

variable {E Y V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup V] [Module ℂ V]
attribute [local instance] NeutralShell.group NeutralShell.measurable NeutralShell.mul
    NeutralShell.invariant NeutralShell.prob NeutralShell.fg NeutralShell.fm
variable {A : CurlLine V} {F : ThinCurrent A} {S : NeutralShell E Y} {ξ : ℂ}
    {C : CommonRead F S ξ} (B : RawPair C)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Ω : H} {field : E →ₗ[ℂ] H} {turn : FixedTurns S} {Φ : Fin turn.n → ℝ → H}
    (word : S.I → H)
    (empty : ∀ i, C.field (C.word i) C.one = ⟪word i,Ω⟫_ℂ)
    (single : ∀ i x, C.field (C.word i) (C.inc x) = ⟪word i,field x⟫_ℂ)

include B empty single in
omit [FiniteDimensional ℂ E] in
theorem reflected_separation : Function.Injective (sendWithUnit Ω field) := by
  intro a b hab
  apply sub_eq_zero.mp
  apply B.detect
  intro i
  have entry (x : ℂ × E) : C.column i x = ⟪word i,sendWithUnit Ω field x⟫_ℂ := by
    rcases x with ⟨c,v⟩
    rw [CommonRead.column,LinearMap.comp_apply,sendWithUnit_apply,sendWithUnit_apply,
      map_add,map_smul,smul_eq_mul,empty,single,inner_add_right,inner_smul_right]
  rw [map_sub,entry,entry,hab,sub_self]

variable {P D : Type} (period : Filter P) (cutoff : Filter D)
    (Q : Fin turn.n → ℝ → P → D → (ℂ × ℂ × E) →ₛₗ[starRingEnd ℂ] (ℂ × ℂ × E) →ₗ[ℂ] ℂ)
    (read : ∀ k, ∀ᶠ t in atTop, ∀ x y,
      Tendsto (fun j : P × D => Q k t j.1 j.2 x y) (period.curry cutoff)
        (𝓝 ⟪x.1 • Φ k t - sendWithUnit Ω field x.2,
            y.1 • Φ k t - sendWithUnit Ω field y.2⟫_ℂ))

/-- The fixed-distance limit is taken before the pair separation shrinks.
The fitted subtraction may depend on both regulator indices. -/
def price_from_signed_rows
    (total : Dense (↑(Submodule.span ℂ (range word)) : Set H))
    (pair : ∀ k i, ∀ᶠ t in atTop,
      C.product (turn.g k) t (C.word i) F.φ F.φ = ⟪word i,Φ k t⟫_ℂ)
    (cost : ∀ k, ∃ b : ℝ, 0 ≤ b ∧ ∀ᶠ t in atTop,
      ∃ᶠ j in period.curry cutoff, ∃ z, (Q k t j.1 j.2 (1,z) (1,z)).re ≤ b^2)
    (source : RawPair C)
    (vac : ∀ i, C.field (C.word i) C.one = ⟪word i,Ω⟫_ℂ)
    (one : ∀ i x, C.field (C.word i) (C.inc x) = ⟪word i,field x⟫_ℂ)
    (fixed : ∀ k, ∀ᶠ t in atTop, ∀ x y,
      Tendsto (fun j : P × D => Q k t j.1 j.2 x y) (period.curry cutoff)
        (𝓝 ⟪x.1 • Φ k t - sendWithUnit Ω field x.2,
            y.1 • Φ k t - sendWithUnit Ω field y.2⟫_ℂ)) :
    SeparatedPrice C Ω field turn Φ where
  word := word
  total := total
  empty := vac
  single := one
  pair := pair
  bound := by
    intro k
    obtain ⟨b,hb,h⟩ := cost k
    refine ⟨b,?_⟩
    filter_upwards [h,fixed k] with t ht hq
    exact reflected_price_limit _ _ _ (reflected_separation source word vac one) hq b hb ht

include read in
omit [FiniteDimensional ℂ E] in
/-- A continuum price gives a finite signed test for every positive slack,
even with a subtraction chosen independently of both regulator indices. -/
theorem reflected_price_recovery
    (R : SeparatedPrice C Ω field turn Φ) (k : Fin turn.n) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ᶠ t in atTop, ∃ z, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ p in period, ∀ᶠ j in cutoff, (Q k t p j (1,z) (1,z)).re < b^2 + ε := by
  obtain ⟨b,hb⟩ := R.bound k
  obtain ⟨_,z,hz⟩ := hb.exists
  have pos := (norm_nonneg _).trans hz
  refine ⟨b,pos,?_⟩
  filter_upwards [hb,read k] with t ht hq
  obtain ⟨v,hv⟩ := ht
  refine ⟨v,fun ε he => ?_⟩
  have lim := Complex.continuous_re.continuousAt.tendsto.comp (hq (1,v) (1,v))
  refine (eventually_curry_iff (l := period) (m := cutoff)
    (p := fun j : P × D => (Q k t j.1 j.2 (1,v) (1,v)).re < b^2 + ε)).mp ?_
  refine lim.eventually (gt_mem_nhds ?_)
  simp only [one_smul,inner_self_eq_norm_sq_to_K]
  change ((‖Φ k t - sendWithUnit Ω field v‖ : ℂ)^2).re < _
  rw [← Complex.ofReal_pow,Complex.ofReal_re]
  exact lt_of_le_of_lt (pow_le_pow_left₀ (norm_nonneg _) hv 2) (lt_add_of_pos_right _ he)

#print axioms XuGap.NativeSchwartz.reflected_separation
#print axioms XuGap.NativeSchwartz.price_from_signed_rows
#print axioms XuGap.NativeSchwartz.reflected_price_recovery
end XuGap.NativeSchwartz
