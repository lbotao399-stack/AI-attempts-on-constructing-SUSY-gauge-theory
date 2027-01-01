import WardInterpolation.Pivots
import WardInterpolation.Lift
import WardInterpolation.Vacuum

/-!
# Finite tests of an ordered current

For each tolerance and finite probe set the output label is shared. Scalars
are local to individual probes. Each scalar is tested against a reference
with empty spectator as well as against the full ordered word.
-/

noncomputable section

open Filter Module
open scoped Topology

namespace WardInterpolation

variable {L I : Type*} [AddCommGroup L] [Module ℂ L]
  (A : Observations L I) (J : Current L I)

/-- Raw finite-test estimates. In particular the output label is chosen
before both tail indices. The two cutoffs can depend on the probe. -/
def TestOn (D : Submodule ℂ L) (x : L) (S : Finset I) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ y ∈ D, ∀ p ∈ S, ∃ c : ℂ, ∀ᶠ d in tailFilter,
    ‖J.anchor p x d - c‖ < ε ∧
    ‖J.flux p x d - (A.insert p y d + c * A.word p d)‖ < ε

/-- The joint design map, with one raw label and one scalar per probe. -/
def columns (D : Submodule ℂ L) (S : Finset I) :
    (D × (↥S → ℂ)) →ₗ[ℂ] (Site → ↥S → ℂ × ℂ) where
  toFun v d p := (v.2 p, A.insert p.val v.1.val d + v.2 p * A.word p.val d)
  map_add' v w := by
    funext d p
    apply Prod.ext
    · rfl
    · simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, Submodule.coe_add, map_add, add_mul]
      exact add_add_add_comm _ _ _ _
  map_smul' c v := by
    funext d p
    apply Prod.ext
    · rfl
    · simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, Submodule.coe_smul,
        map_smul, RingHom.id_apply, smul_eq_mul, mul_add, mul_assoc]

/-- The paired raw arrays for one finite block. -/
def blockTarget (x : L) (S : Finset I) (d : Site) (p : ↥S) : ℂ × ℂ :=
  (J.anchor p.val x d, J.flux p.val x d)

/-- One choice of coefficients before the two cutoffs, at one tolerance. -/
def closeAt {V E : Type*} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a : V →ₗ[ℂ] (Site → E)) (b : Site → E) (ε : ℝ) : Prop :=
  ∃ v, ∀ᶠ d in tailFilter, ‖b d - a v d‖ < ε

/-- A finite block may use the product norm and one common tail.
This changes neither the approximant nor the two residuals. -/
theorem testOn_iff_norm (D : Submodule ℂ L) (x : L) (S : Finset I) :
    TestOn A J D x S ↔
      ∀ ε : ℝ, 0 < ε → closeAt (columns A D S) (blockTarget J x S) ε := by
  classical
  constructor
  · intro h ε hε
    obtain ⟨y, hy, fit⟩ := h ε hε
    choose c hc using fun p : ↥S => fit p.val p.property
    refine ⟨(⟨y, hy⟩, c), ?_⟩
    filter_upwards [eventually_all.mpr hc] with d hd
    apply (pi_norm_lt_iff hε).mpr
    intro p
    rw [Prod.norm_def]
    exact max_lt (hd p).1 (hd p).2
  · intro h ε hε
    obtain ⟨v, hv⟩ := h ε hε
    refine ⟨v.1.val, v.1.property, fun p hp => ⟨v.2 ⟨p, hp⟩, ?_⟩⟩
    filter_upwards [hv] with d hd
    have hi := (pi_norm_lt_iff hε).mp hd ⟨p, hp⟩
    rw [Prod.norm_def] at hi
    exact max_lt_iff.mp hi

/-- Within one test the approximating labels and scalars can all vary
with ε. Pass to an exact class *before* extracting any vacuum scalar. -/
theorem exact_test {D : Submodule ℂ L} [FiniteDimensional ℂ D] {x : L} {S : Finset I}
    (h : TestOn A J D x S) :
    ∃ y ∈ D, ∀ p ∈ S, observe A y p = correct A J x p := by
  obtain ⟨v, hv⟩ := block_closure (columns A D S) (blockTarget J x S)
    ((testOn_iff_norm A J D x S).mp h)
  refine ⟨v.1.val, v.1.property, ?_⟩
  intro p hp
  let i : ↥S := ⟨p, hp⟩
  have hi := (tendsto_pi_nhds.mp hv) i
  exact read_of_matches A J (c := v.2 i) ⟨hi.fst_nhds, hi.snd_nhds⟩

/-- Conversely an exact class fit supplies both raw error bounds with the
same label at every tolerance. -/
theorem test_of_exact {D : Submodule ℂ L} {x y : L} {S : Finset I} (hy : y ∈ D)
    (e : ∀ p ∈ S, observe A y p = correct A J x p) : TestOn A J D x S := by
  intro ε hε
  refine ⟨y, hy, ?_⟩
  intro p hp
  have h := matches_of_read A J (e p hp)
  refine ⟨scalar (readArray (J.anchor p x)), ?_⟩
  have h₁ := Metric.tendsto_nhds.mp h.1 ε hε
  have h₂ := Metric.tendsto_nhds.mp h.2 ε hε
  simp only [dist_zero_right] at h₁ h₂
  exact h₁.and h₂

/-- Budget in units of paired probes, counted *after* taking the joint
kernel of all observations. -/
def budget (D : Submodule ℂ L) : ℕ := finrank ℂ (D.map (observe A)) + 1

theorem budget_le (D : Submodule ℂ L) [FiniteDimensional ℂ D] :
    budget A D ≤ finrank ℂ D + 1 :=
  Nat.succ_le_succ (Submodule.finrank_map_le _ _)

/-- A specification for a single input. The right side uses one raw
label on the whole probe type, even across different selections. -/
theorem finite_iff {D : Submodule ℂ L} [FiniteDimensional ℂ D] (x : L) :
    (∀ S : Finset I, S.card ≤ budget A D → TestOn A J D x S) ↔
      ∃ y ∈ D, observe A y = correct A J x := by
  constructor
  · intro h
    change correct A J x ∈ D.map (observe A)
    apply mem_of_small_restrictions
    intro S hs
    obtain ⟨y, hy, ey⟩ := exact_test A J (h S hs)
    exact ⟨observe A y, ⟨y, hy, rfl⟩, ey⟩
  · rintro ⟨y, hy, ey⟩ S _
    exact test_of_exact A J hy fun p _ => congrFun ey p

/-- If no common output exists, one finite block rejects all labels and
all local scalars at a fixed positive tolerance. Failure is frequent in
the ordered filter. It need not be eventually uniform. -/
theorem tail_obstruction {D : Submodule ℂ L} [FiniteDimensional ℂ D] {x : L}
    (h : ¬∃ y ∈ D, observe A y = correct A J x) :
    ∃ S : Finset I, S.card ≤ budget A D ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ y ∈ D, ∃ p ∈ S, ∀ c : ℂ, ∃ᶠ d in tailFilter,
        ¬ (‖J.anchor p x d - c‖ < ε ∧
          ‖J.flux p x d - (A.insert p y d + c * A.word p d)‖ < ε) := by
  have h' := mt (finite_iff A J (D := D) x).mp h
  unfold TestOn at h'
  push_neg at h'
  obtain ⟨S, hs, ε, he, bad⟩ := h'
  refine ⟨S, hs, ε, he, fun y hy => ?_⟩
  obtain ⟨p, hp, no⟩ := bad y hy
  refine ⟨p, hp, fun c => ?_⟩
  exact Filter.not_eventually.mp (no c)

end WardInterpolation
end
