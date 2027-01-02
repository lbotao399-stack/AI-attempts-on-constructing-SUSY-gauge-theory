import Paper.Target
import Step18Core

/-! Native import replay PENDING (see NATIVE-STATUS.md).
Step 18 for the literal `Paper.Target` separated word correlations.
The prior-step hypotheses are exactly the restrictions of Step 05 (comparison),
Step 14 (cutoff limits), and Step 15 (period limits) used by the argument.
No mass gap, rotation, energy bound, sector construction, or Wightman theory is assumed. -/
namespace Paper.Step18Native
open Filter
open scoped Topology SchwartzMap ComplexConjugate
open Step18Core
noncomputable section

abbrev Word := List (Field × 𝓢(Space, ℂ))
abbrev RawWord := List (Field × (Space → ℂ))
abbrev Read := RawWord → ℂ

/-- The common selected physical lattice trajectory, before selecting any word. -/
structure Array where
  c : SU2 → ℝ
  N : ℕ → ℕ → ℕ+
  a : ℕ → ℕ → ℝ
  β : ℕ → ℕ → ℝ
  Z : ℕ → ℕ → Matrix Field Field ℂ
  d : ℕ → ℝ
  cutoff : IsCutoff c
  period : ∀ p n, (N p n : ℝ) * a p n = d p
  spacings : ∀ p n, 0 < a p n

/-- Every reading is exactly the normalized original `Paper.latticeCorrelation`. -/
def Array.read (X : Array) (p n : ℕ) : Read := fun w =>
  latticeCorrelation (N := X.N p n) (X.a p n) (X.β p n) X.c (X.Z p n)
    (fun j : Fin w.length => (w.get j).1) (fun x => ∏ j : Fin w.length, (w.get j).2 (x j))

def raw (w : Word) : RawWord := w.map fun e => (e.1, (e.2 : Space → ℂ))

/-- Actual time reflection at μ=3, or the coordinate reflection after changing axis. -/
def mirror (μ : Fin 4) (x : Space) : Space := x - (2 * x μ) • EuclideanSpace.single μ 1

/-- The reflection on labels: for μ=3 this is precisely `Paper.conjugation`.
Other coordinate directions use the corresponding physical rotated reflection. -/
abbrev Reflection := Fin 4 → Field → Field → ℂ

/-- Each reflected field is expanded into the original target labels, and the word order is reversed. -/
def reflected (R : Reflection) (μ : Fin 4) (w : Word) (l : Fin w.length → Field) : RawWord :=
  List.ofFn fun j =>
    let e := w.get j.rev
    (l j, fun x => R μ e.1 (l j) * conj (e.2 (mirror μ x)))

/-- This is the physical reflected entry with all label-mixing coefficients retained. -/
def entry (S : Read) (R : Reflection) (μ : Fin 4) (w v : Word) : ℂ :=
  ∑ l : Fin w.length → Field, S (reflected R μ w l ++ raw v)

/-- A finite family in one negative half. The common compact set is simply the union of the finite compact supports.
Time supports are mutually strictly ordered within each word, as in the target's separated reading. -/
structure Family (μ : Fin 4) (k : ℕ) where
  words : Fin k → Word
  support : Set Space
  compact : IsCompact support
  negative : ∀ x ∈ support, x μ < 0
  contained : ∀ i e, e ∈ words i → tsupport (e.2 : Space → ℂ) ⊆ support
  ordered : ∀ i, (words i).Pairwise fun e f => ∀ x ∈ tsupport (e.2 : Space → ℂ),
    ∀ y ∈ tsupport (f.2 : Space → ℂ), y μ < x μ

/-- No word moves with the cutoff. The same compact family stays in the half of a selected period. -/
def Family.inHalf {μ : Fin 4} {k : ℕ} (F : Family μ k) (d : ℝ) : Prop :=
  ∀ x ∈ F.support, -(d/2) < x μ ∧ x μ < 0

/-- The compact carrier is not an extra bound: it is the finite union of test supports. -/
def wordSupport : Word → Set Space
  | [] => ∅
  | e :: w => tsupport (e.2 : Space → ℂ) ∪ wordSupport w

theorem wordSupport_compact (w : Word) (h : ∀ e ∈ w, HasCompactSupport (e.2 : Space → ℂ)) :
    IsCompact (wordSupport w) := by
  induction w with
  | nil => exact isCompact_empty
  | cons e w ih =>
    exact (h e List.mem_cons_self).union (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem wordSupport_contains (w : Word) (e : Field × 𝓢(Space, ℂ)) (he : e ∈ w) :
    tsupport (e.2 : Space → ℂ) ⊆ wordSupport w := by
  induction w with
  | nil => simp at he
  | cons a w ih =>
    rcases List.mem_cons.mp he with rfl | hw
    · exact Set.subset_union_left
    · exact (ih hw).trans Set.subset_union_right

theorem wordSupport_property (w : Word) (P : Space → Prop)
    (h : ∀ e ∈ w, ∀ x ∈ tsupport (e.2 : Space → ℂ), P x) : ∀ x ∈ wordSupport w, P x := by
  induction w with
  | nil => simp [wordSupport]
  | cons e w ih =>
    intro x hx
    change x ∈ tsupport (e.2 : Space → ℂ) ∪ wordSupport w at hx
    rcases hx with h1 | h2
    · exact h e List.mem_cons_self x h1
    · exact ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) x h2

/-- Every ordinary finite family of compact ordered negative-half test words has such a carrier. -/
def Family.ofWords {μ : Fin 4} {k : ℕ} (w : Fin k → Word)
    (compact : ∀ i e, e ∈ w i → HasCompactSupport (e.2 : Space → ℂ))
    (negative : ∀ i e, e ∈ w i → ∀ x ∈ tsupport (e.2 : Space → ℂ), x μ < 0)
    (ordered : ∀ i, (w i).Pairwise fun e f => ∀ x ∈ tsupport (e.2 : Space → ℂ),
      ∀ y ∈ tsupport (f.2 : Space → ℂ), y μ < x μ) : Family μ k where
  words := w
  support := ⋃ i, wordSupport (w i)
  compact := isCompact_iUnion fun i => wordSupport_compact (w i) (compact i)
  negative x hx := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact wordSupport_property (w i) (fun y => y μ < 0) (negative i) x hi
  contained i e he := (wordSupport_contains (w i) e he).trans (Set.subset_iUnion (fun j : Fin k => wordSupport (w j)) i)
  ordered := ordered

/-- Strict membership of a compact carrier in the half gives the fixed positive margin required by Step 05. -/
theorem Family.margin {μ : Fin 4} {k : ℕ} (F : Family μ k) {d : ℝ} (h : F.inHalf d) :
    ∃ η > 0, ∀ x ∈ F.support, -(d/2) + η ≤ x μ ∧ x μ ≤ -η := by
  by_cases hn : F.support.Nonempty
  · obtain ⟨a, ha, hmin⟩ := F.compact.exists_isMinOn hn (f := fun x : Space => x μ) (by fun_prop)
    obtain ⟨b, hb, hmax⟩ := F.compact.exists_isMaxOn hn (f := fun x : Space => x μ) (by fun_prop)
    have ha' := (h a ha).1
    have hb' := (h b hb).2
    refine ⟨min (a μ + d/2) (-b μ), lt_min (by linarith) (by linarith), ?_⟩
    intro x hx
    have h1 : a μ ≤ x μ := hmin hx
    have h2 : x μ ≤ b μ := hmax hx
    exact ⟨by linarith [min_le_left (a μ + d/2) (-b μ)], by linarith [min_le_right (a μ + d/2) (-b μ)]⟩
  · exact ⟨1, one_pos, fun x hx => (hn ⟨x,hx⟩).elim⟩

def Family.matrix {μ : Fin 4} {k : ℕ} (F : Family μ k) (R : Reflection) (S : Read) : Fin k → Fin k → ℂ :=
  fun i j => entry S R μ (F.words i) (F.words j)

/-- Only the needed restriction of the earlier Step 05 comparison. It is the actual finite target form,
approximated by nonnegative real auxiliary forms; the paper's modulus estimate implies this version. -/
def Step05Input (X : Array) (R : Reflection) : Prop :=
  ∀ p μ k (F : Family μ k), F.inHalf (X.d p) → ∀ c : Fin k → ℂ,
    ∀ ε > 0, ∃ᶠ n in atTop, ∃ r : ℝ, 0 ≤ r ∧
      ‖gram c (F.matrix R (X.read p n)) - r‖ ≤ ε

/-- Only the needed restriction of earlier Step 14: a single selected cutoff subsequence at each period,
with the same finite-word evaluation on every reflected target label choice. -/
def Step14Input (X : Array) (R : Reflection) (S : ℕ → Read) : Prop :=
  ∀ p μ k (F : Family μ k), F.inHalf (X.d p) → ∀ i j (l : Fin (F.words i).length → Field),
    Tendsto (fun n => X.read p n (reflected R μ (F.words i) l ++ raw (F.words j))) atTop
      (𝓝 (S p (reflected R μ (F.words i) l ++ raw (F.words j))))

/-- Only the needed restriction of earlier Step 15: infinite periods and the same reflected word limits. -/
def Step15Input (X : Array) (R : Reflection) (S : ℕ → Read) (L : Read) : Prop :=
  Tendsto X.d atTop atTop ∧ ∀ μ k (F : Family μ k) i j (l : Fin (F.words i).length → Field),
    Tendsto (fun p => S p (reflected R μ (F.words i) l ++ raw (F.words j))) atTop
      (𝓝 (L (reflected R μ (F.words i) l ++ raw (F.words j))))

/-- The native separated Step 18, at fixed periods and in the infinite-volume limit.
The same reflection matrix is used before and after both limits. -/
def Step18 (X : Array) (R : Reflection) (S : ℕ → Read) (L : Read) : Prop :=
  (∀ p μ k (F : Family μ k), F.inHalf (X.d p) → ∀ c : Fin k → ℂ,
    PositiveReal (gram c (F.matrix R (S p)))) ∧
  (∀ μ k (F : Family μ k) (c : Fin k → ℂ), PositiveReal (gram c (F.matrix R L)))

/-- Axis-specific version, so the literal time-axis result does not assume the other three reflection identities. -/
theorem step18_axis (X : Array) (R : Reflection) (S : ℕ → Read) (L : Read) (μ : Fin 4)
    (h05 : ∀ p k (F : Family μ k), F.inHalf (X.d p) → ∀ c : Fin k → ℂ,
      ∀ ε > 0, ∃ᶠ n in atTop, ∃ r : ℝ, 0 ≤ r ∧ ‖gram c (F.matrix R (X.read p n)) - r‖ ≤ ε)
    (h14 : ∀ p k (F : Family μ k), F.inHalf (X.d p) → ∀ i j (l : Fin (F.words i).length → Field),
      Tendsto (fun n => X.read p n (reflected R μ (F.words i) l ++ raw (F.words j))) atTop
        (𝓝 (S p (reflected R μ (F.words i) l ++ raw (F.words j)))))
    (hd : Tendsto X.d atTop atTop)
    (h15 : ∀ k (F : Family μ k) i j (l : Fin (F.words i).length → Field),
      Tendsto (fun p => S p (reflected R μ (F.words i) l ++ raw (F.words j))) atTop
        (𝓝 (L (reflected R μ (F.words i) l ++ raw (F.words j))))) :
    (∀ p k (F : Family μ k), F.inHalf (X.d p) → ∀ c : Fin k → ℂ,
      PositiveReal (gram c (F.matrix R (S p)))) ∧
    (∀ k (F : Family μ k) (c : Fin k → ℂ), PositiveReal (gram c (F.matrix R L))) := by
  have fixed : ∀ p k (F : Family μ k), F.inHalf (X.d p) → ∀ c : Fin k → ℂ,
      PositiveReal (gram c (F.matrix R (S p))) := by
    intro p k F half c
    apply fixed_period c (fun n => F.matrix R (X.read p n)) (F.matrix R (S p))
    · intro i j
      exact tendsto_finsetSum _ fun l _ => h14 p k F half i j l
    · exact h05 p k F half c
  refine ⟨fixed, ?_⟩
  intro k F c
  apply period_limit c (fun p => F.matrix R (S p)) (F.matrix R L)
  · intro i j
    exact tendsto_finsetSum _ fun l _ => h15 k F i j l
  · filter_upwards [eventual_half X.d hd (fun x : Space => x μ) (by fun_prop) F.support F.compact F.negative] with p hp
    exact fixed p k F hp c

theorem step18 (X : Array) (R : Reflection) (S : ℕ → Read) (L : Read)
    (h05 : Step05Input X R) (h14 : Step14Input X R S) (h15 : Step15Input X R S L) : Step18 X R S L := by
  have h μ := step18_axis X R S L μ (fun p => h05 p μ) (fun p => h14 p μ) h15.1 (h15.2 μ)
  exact ⟨fun p μ => (h μ).1 p, fun μ => (h μ).2⟩

/-- The literal target's time reflection, with its exact Majorana coefficients, is the μ=3 specialisation. -/
theorem time_reflection_def (R : Reflection) (hR : R 3 = conjugation) (w : Word)
    (l : Fin w.length → Field) :
    reflected R 3 w l = List.ofFn (fun j => let e := w.get j.rev;
      (l j, fun x => conjugation e.1 (l j) * conj (e.2 (mirror 3 x)))) := by
  unfold reflected
  rw [hR]

end
end Paper.Step18Native
#print axioms Paper.Step18Native.step18
#print axioms Paper.Step18Native.step18_axis
#print axioms Paper.Step18Native.Family.margin
#print axioms Paper.Step18Native.Family.ofWords
#print axioms Paper.Step18Native.time_reflection_def
