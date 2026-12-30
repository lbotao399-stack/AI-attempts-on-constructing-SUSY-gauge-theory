import Recon.Stmt.NullP
import LatticeDag.Split.Fields.Assemble

/-!
# `NullInP` and `PeriodicDerivative` from `NullOnP`, and back

`nullInP_of` uses one pair without derivatives, `periodicDerivative_of` the pairs `(∂_μ V, [])` and `(V, [μ])`.
`nullOnP_of` is the converse: with the facts about the limit of A, `NullOnP` asks nothing more than the two leaves together.
-/

noncomputable section

open GoT LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Xi LatticeDag.FieldNodes Filter

namespace Recon
namespace NullP

variable {P : Programme} {E : Euclid P} {X : Auxiliary P} {s : Selection P.R} {q e : ℕ → ℕ}

theorem tests_mid {L : Type} (l l' : Word L) (V : L) (f : Test) : tests (l ++ (V, f) :: l') = tests l ++ f :: tests l' := by simp [tests]

theorem dirs_support (γ : List (Fin 4)) (f : Test) : tsupport (dirs γ f) ⊆ tsupport f := by
  induction γ with
  | nil => exact subset_rfl
  | cons μ γ ih => exact (tsupport_partialT μ _).trans ih

theorem sepA_shrink {a b : List Test} {f g : Test} (c : tsupport g ⊆ tsupport f) (h : SepA (a ++ f :: b)) : SepA (a ++ g :: b) := by
  simp only [SepA, List.pairwise_append, List.pairwise_cons, List.mem_append, List.mem_cons] at h ⊢
  obtain ⟨h1, h2, ⟨h3, h4⟩, h5⟩ := h
  refine ⟨?_, h2, ⟨fun u hu => (h3 u hu).mono_left c, h4⟩, fun u hu v hv => ?_⟩
  · rintro u (hu | rfl | hu)
    · exact h1 u (Or.inl hu)
    · exact (h1 f (Or.inr (Or.inl rfl))).isCompact.of_isClosed_subset (isClosed_tsupport _) c
    · exact h1 u (Or.inr (Or.inr hu))
  · rcases hv with rfl | hv
    · exact (h5 u hu f (Or.inl rfl)).mono_right c
    · exact h5 u hu v (Or.inr hv)

/-- The limit of A at mass zero: a functional with the local rules that separates the labels. -/
theorem limit0 (lf : LatticeFacts P E) (c : ClosedLeaves) (ch : Chosen P E) (sw : SeparatedWords P E) (mz : MassZero X)
    (hq : StrictMono q) (he : StrictMono e) (cv : Converges X s q e) :
    ∃ ω : Word (P.limit s).T.L → ℂ, Rules (P.limit s).T SepA ω ∧
      (∀ V, V ≠ 0 → ∃ (g : Test) (l : Word (P.limit s).T.L), SepA (tests ((V, g) :: l)) ∧ ω ((V, g) :: l) ≠ 0) ∧
      ∀ l : Word Label, SepA (tests l) → Tiny fun i N => corr0 X (s.p (q i)) (s.c (e N)) l - ω (rd s l) := by
  have B := built lf c ch s
  have cl := clauses (lf.points s) (lf.trans s) (lf.rot s) (lf.der s) B
  have hω := limitA sw s B hq he cv.wordsA
  have r := rep_of_limit sw s B hq he hω
  refine ⟨_, rules cl r, separating cl r, fun l hl => ?_⟩
  have := ((mz s l hl).sub hq he).add (tiny_of_iterLim (hω l hl))
  exact this.congr fun i N => sub_add_sub_cancel _ _ _

/-- A function of one label that is linear. -/
def lin {L : Type} [AddCommGroup L] [Module ℂ L] (F : L → ℂ) (h : ∀ (c : ℂ) V W, F (c • V + W) = c * F V + F W) : L →ₗ[ℂ] ℂ :=
  have z : F 0 = 0 := by have := h 1 0 0; simpa using this
  { toFun := F
    map_add' := fun V W => by have := h 1 V W; simpa using this
    map_smul' := fun c V => by have := h c V 0; simpa [z] using this }

/-- The functional of A as a function of the label in one place. -/
def linA {T : Theory} {ω : Word T.L → ℂ} (r : Rules T SepA ω) (l l' : Word T.L) (f : Test) (h : SepA (tests l ++ f :: tests l')) : T.L →ₗ[ℂ] ℂ :=
  lin (fun V => ω (l ++ (V, f) :: l')) fun c V W => r.label l l' V W c f (by rwa [tests_mid])

/-- The words of P as a function of the label in one place. -/
def linP (X : Auxiliary P) (i N : ℕ) (l l' : Word Label) (f : Test) : Label →ₗ[ℂ] ℂ :=
  lin (fun V => X.corr i N (l ++ (V, f) :: l')) fun c V W => Periodic.corr_label X i N l l' V W c f

end NullP

open NullP

variable {P : Programme} {E : Euclid P} {X : Auxiliary P}

/-- **`NullInP` from `NullOnP`**: one pair without derivatives. -/
theorem nullInP_of (h : NullOnP X) (lf : LatticeFacts P E) (c : ClosedLeaves) (ch : Chosen P E)
    (sw : SeparatedWords P E) (mz : MassZero X) : NullInP X := by
  intro s q e e0 hq he cv l₁ l₂ V f hV hd
  obtain ⟨ω, r, -, lim⟩ := limit0 lf c ch sw mz hq he cv
  refine (h s q e e0 hq he cv [(V, [])] (fun l l' g hg => ?_) l₁ l₂ f (by rwa [tests_mid] at hd)).congr fun i N => by simp [dirs]
  have a := lim (l ++ (V, g) :: l') (by rwa [tests_mid])
  have z : ω (rd s (l ++ (V, g) :: l')) = 0 := by
    rw [rd_append, rd_cons, hV]
    exact (linA r (rd s l) (rd s l') g (by rwa [tests_rd, tests_rd])).map_zero
  exact a.congr fun i N => by simp [dirs, z]

/-- **`PeriodicDerivative` from `NullOnP`**: the pairs `(∂_μ V, [])` and `(V, [μ])`. -/
theorem periodicDerivative_of (h : NullOnP X) (lf : LatticeFacts P E) (c : ClosedLeaves) (ch : Chosen P E) : Split.PeriodicDerivative X E := by
  intro sw _ mz _ s q e e0 hq he cv l₁ l₂ V μ f hd
  obtain ⟨ω, r, -, lim⟩ := limit0 lf c ch sw mz hq he cv
  refine (h s q e e0 hq he cv [((E.o s).der μ V, []), (V, [μ])] (fun l l' g hg => ?_) l₁ l₂ f (by rwa [tests_mid] at hd)).congr
    fun i N => by simp [dirs]
  have a := (lim (l ++ ((E.o s).der μ V, g) :: l') (by rwa [tests_mid])).add
    (lim (l ++ (V, partialT μ g) :: l') (by rw [tests_mid]; exact sepA_shrink (tsupport_partialT μ g) hg))
  have z := r.der (rd s l) (rd s l') ((P.limit s).read V) μ g (by rwa [tests_mid, tests_rd, tests_rd])
  rw [(built lf c ch s).der] at z
  refine a.congr fun i N => ?_
  simp only [rd_append, rd_cons, z, dirs, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, List.sum_cons, List.sum_nil]
  ring

namespace NullP

/-- The derivatives on the label in place of the test function: `(-1)^|γ| ∂_γ V`. -/
def up (o : Ops) : List (Fin 4) → Label → Label
  | [], V => V
  | μ :: γ, V => up o γ (-(o.der μ V))

theorem upA {s : Selection P.R} (B : Built s.S (E.G s) (E.o s) (P.limit s)) {ω : Word (P.limit s).T.L → ℂ}
    (r : Rules (P.limit s).T SepA ω) (l l' : Word (P.limit s).T.L)
    (f : Test) (h : SepA (tests l ++ f :: tests l')) (γ : List (Fin 4)) (V : Label) :
    ω (l ++ ((P.limit s).read V, dirs γ f) :: l') = ω (l ++ ((P.limit s).read (up (E.o s) γ V), f) :: l') := by
  induction γ generalizing V with
  | nil => rfl
  | cons μ γ ih =>
    have hs := sepA_shrink (dirs_support γ f) h
    have d := r.der l l' ((P.limit s).read V) μ (dirs γ f) (by rwa [tests_mid])
    have n := (linA r l l' (dirs γ f) hs).map_neg ((P.limit s).read ((E.o s).der μ V))
    change ω (l ++ (-(P.limit s).read ((E.o s).der μ V), dirs γ f) :: l') = -ω (l ++ ((P.limit s).read ((E.o s).der μ V), dirs γ f) :: l') at n
    rw [B.der] at d
    rw [up, ← ih, map_neg, n, d, neg_neg]
    rfl

theorem upP {s : Selection P.R} {q e : ℕ → ℕ} {l₁ l₂ : Word Label} {f : Test} (h : SepP X.d (tests l₁ ++ f :: tests l₂))
    (d : ∀ (V : Label) (μ : Fin 4) (f : Test), SepP X.d (tests (l₁ ++ (V, f) :: l₂)) →
      Tiny fun i N => X.corr (s.p (q i)) (s.c (e N)) (l₁ ++ ((E.o s).der μ V, f) :: l₂)
        + X.corr (s.p (q i)) (s.c (e N)) (l₁ ++ (V, partialT μ f) :: l₂))
    (γ : List (Fin 4)) (V : Label) :
    Tiny fun i N => X.corr (s.p (q i)) (s.c (e N)) (l₁ ++ (V, dirs γ f) :: l₂)
      - X.corr (s.p (q i)) (s.c (e N)) (l₁ ++ (up (E.o s) γ V, f) :: l₂) := by
  induction γ generalizing V with
  | nil => exact (tiny_of_iterLim (iterLim_const 0)).congr fun i N => by simp [dirs, up]
  | cons μ γ ih =>
    have a := (d V μ (dirs γ f) (sepP_shrink (V := V) (dirs_support γ f) (by rwa [tests_mid]))).add (ih (-((E.o s).der μ V)))
    refine a.congr fun i N => ?_
    have n := (linP X (s.p (q i)) (s.c (e N)) l₁ l₂ (dirs γ f)).map_neg ((E.o s).der μ V)
    change X.corr _ _ (l₁ ++ (-((E.o s).der μ V), dirs γ f) :: l₂) = -X.corr _ _ (l₁ ++ ((E.o s).der μ V, dirs γ f) :: l₂) at n
    rw [n]
    change _ = X.corr _ _ (l₁ ++ (V, partialT μ (dirs γ f)) :: l₂) - X.corr _ _ (l₁ ++ (up (E.o s) γ (-((E.o s).der μ V)), f) :: l₂)
    ring

theorem sum_sub {α : Type} (d : List α) (F G : α → ℂ) : (d.map fun a => F a - G a).sum = (d.map F).sum - (d.map G).sum := by
  induction d with
  | nil => simp
  | cons a d ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem tiny_list {α : Type} (d : List α) {F : α → ℕ → ℕ → ℂ} (h : ∀ a, Tiny (F a)) : Tiny fun i N => (d.map fun a => F a i N).sum := by
  induction d with
  | nil => exact (tiny_of_iterLim (iterLim_const 0)).congr fun i N => by simp
  | cons a d ih => exact ((h a).add ih).congr fun i N => by simp

end NullP

/-- **The converse.** With the facts about the limit of A, `NullOnP` asks nothing more than the two leaves:
move the derivatives to the labels; the sum of the labels vanishes in A. -/
theorem nullOnP_of (null : NullInP X) (der : Split.PeriodicDerivative X E) (lf : LatticeFacts P E) (c : ClosedLeaves)
    (ch : Chosen P E) (sw : SeparatedWords P E)
    (mz : MassZero X) : NullOnP X := by
  intro s q e e0 hq he cv d hA l₁ l₂ f hd
  have B := built lf c ch s
  obtain ⟨ω, r, sep, lim⟩ := limit0 lf c ch sw mz hq he cv
  set W : Label := (d.map fun p => up (E.o s) p.2 p.1).sum with hW
  have zero : (P.limit s).read W = 0 := by
    by_contra ne
    obtain ⟨g, w, hs, nz⟩ := sep _ ne
    obtain ⟨l, rfl⟩ := lift_word (s := s) B.onto w
    have hs' : SepA (tests ([] : Word (P.limit s).T.L) ++ g :: tests (rd s l)) := hs
    have hl : SepA (tests ([] : Word Label) ++ g :: tests l) := by rwa [tests_rd] at hs'
    have a := tiny_list d (F := fun p i N => corr0 X (s.p (q i)) (s.c (e N)) ([] ++ (p.1, dirs p.2 g) :: l) - ω (rd s ([] ++ (p.1, dirs p.2 g) :: l)))
      fun p => lim _ (by rw [tests_mid]; exact sepA_shrink (dirs_support _ g) hl)
    have b := (hA [] l g hl).add a.neg
    have e1 : (d.map fun p => ω (rd s ([] ++ (p.1, dirs p.2 g) :: l))).sum = ω (((P.limit s).read W, g) :: rd s l) := by
      have m := map_list_sum ((linA r [] (rd s l) g hs').comp (P.limit s).read) (d.map fun p => up (E.o s) p.2 p.1)
      rw [List.map_map] at m
      refine Eq.trans ?_ m.symm
      exact congrArg List.sum (List.map_congr_left fun p _ => upA B r [] (rd s l) g hs' p.2 p.1)
    have t : Tiny fun _ _ => ω (((P.limit s).read W, g) :: rd s l) := b.congr fun i N => by
      rw [← e1, sum_sub]; ring
    exact nz ((iterLim_const _).unique (iterLim_of_tiny t (iterLim_const _)))
  have a := null s q e e0 hq he cv l₁ l₂ W f zero (by rwa [tests_mid])
  have b := tiny_list d fun p => upP (E := E) hd (fun V μ g hg => der sw lf.der mz null s q e e0 hq he cv l₁ l₂ V μ g hg) p.2 p.1
  refine (a.add b).congr fun i N => ?_
  have m := map_list_sum (linP X (s.p (q i)) (s.c (e N)) l₁ l₂ f) (d.map fun p => up (E.o s) p.2 p.1)
  rw [List.map_map] at m
  have m' : X.corr (s.p (q i)) (s.c (e N)) (l₁ ++ (W, f) :: l₂) =
      (d.map fun p => X.corr (s.p (q i)) (s.c (e N)) (l₁ ++ (up (E.o s) p.2 p.1, f) :: l₂)).sum := m
  rw [m', sum_sub]; ring

end Recon
