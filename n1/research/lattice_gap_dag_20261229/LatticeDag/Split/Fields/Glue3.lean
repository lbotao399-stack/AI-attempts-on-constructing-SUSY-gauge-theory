import LatticeDag.Split.Fields.Glue2
import LatticeDag.Ordered.Root

/-!
# The words of separated tests from rotations and from ordered points

`SeparatedWords`, `SmoothPoints` and the clause `covariant` of `Rotations` follow from two smaller statements of the notes: the rotation formula (4) of the
Symmetry note for the words, and a smooth kernel for words that are ordered in time. The exchange of neighbours is an identity of the lattice (`Exchange`).
-/

noncomputable section
namespace LatticeDag.Split
open Filter Topology Function MeasureTheory Complex Matrix GoT LatticeGap LatticeGap.Xi Xi Compact BoundsSplit FieldNodes LatticeDag.Symmetry OneMap
open scoped ContDiff

variable {P : Programme}

/-- **Leaf, core.** (the Ward identity of rotations; the notes assume vacuum energy zero, so in the root it has the premises `Energy.Choice` and
`Energy.BoxFlux`). `R` is the rotation of points that belongs to `(A, B)` in `SU(2) × SU(2)`; `R'` is the renormalization of the notes, with ordered letters.
[OA overlap_schedule_symmetry_dec26.md, Theorem 2 (b), l.119-123: "for all words and all `u ∈ Spin(4)`:
`ω(∏ O(D(u)V_i; g_i∘u⁻¹)) = ω(∏ O(V_i; g_i))`"]
Difference from the note: the note speaks about one limit functional, with one subsequence of cutoffs for all periods. `Tiny` asks the same if the subsequence of cutoffs
may be another one for each period, as `SeparatedWordsO` does. The proof in the note looks at one period after the other (compare l. 459-460 there: "For a fixed period of the
sequence, a limit of the functional along any subsequence"). "Every selection" needs the same thinning of the trajectory as `VariationDescends`: a `Selection`
contains the convergence of time-ordered words only, and after the thinning the limits of all separated words exist.
A proof must not use `OrderedKernel` or anything derived from it, because the proof of `OrderedKernel` uses this statement. The smooth functions and the cone for the
low multiplet, which the notes use here, have to be proved separately. -/
def WordRotationO (P : Programme) (R' : Renormalization P.tr) (o : Selection P.R → Ops) : Prop :=
  ∀ (s : Selection P.R) (A B : SL2), A.1 ∈ unitaryGroup (Fin 2) ℂ → B.1 ∈ unitaryGroup (Fin 2) ℂ → ∀ R : E4 ≃ₗᵢ[ℝ] E4,
    (∀ x, euc (R x) = A.1 * euc x * B.1ᵀ) → ∀ (k : ℕ) (V : Fin k → Label) (f : Fin k → Test), Sp f →
      Tiny fun i N => Ordered.corrAO R' (s.p i) (s.c N) (List.ofFn fun j => ((o s).rot (A, B) (V j), turnT R (f j))) -
        Ordered.corrAO R' (s.p i) (s.c N) (List.ofFn fun j => (V j, f j))

/-- The same for the plain fields of `P.R`. This is not a leaf. -/
def WordRotation (P : Programme) (o : Selection P.R → Ops) : Prop :=
  ∀ (s : Selection P.R) (A B : SL2), A.1 ∈ unitaryGroup (Fin 2) ℂ → B.1 ∈ unitaryGroup (Fin 2) ℂ → ∀ R : E4 ≃ₗᵢ[ℝ] E4,
    (∀ x, euc (R x) = A.1 * euc x * B.1ᵀ) → ∀ (k : ℕ) (V : Fin k → Label) (f : Fin k → Test), Sp f →
      Tiny fun i N => P.R.corr (s.p i) (s.c N) (fun j => (o s).rot (A, B) (V j)) (fun j => turnT R (f j)) - P.R.corr (s.p i) (s.c N) V f

theorem sp_turn {k : ℕ} (R : E4 ≃ₗᵢ[ℝ] E4) {f : Fin k → Test} (hf : Sp f) : Sp fun j => turnT R (f j) :=
  ⟨fun j => ((hf.1 j).image R.continuous).of_isClosed_subset (isClosed_tsupport _) fun y hy =>
      ⟨R.symm y, turnT_support R _ hy, R.apply_symm_apply y⟩,
    fun a b n => Set.disjoint_left.2 fun y hy hy' => Set.disjoint_left.1 (hf.2 a b n) (turnT_support R _ hy) (turnT_support R _ hy')⟩

/-- Plain and ordered words have the same limits (`Ordered.Near`, proved from the leaf `Ordered.Contact`). -/
theorem wordRotation_of_ordered {R' : Renormalization P.tr} {o : Selection P.R → Ops} (h : Ordered.Near P.tr (Xi.corrA P.R) (Ordered.corrAO R'))
    (n : WordRotationO P R' o) : WordRotation P o := by
  intro s A B hA hB R hR k V f hf
  have t1 := h.tiny s ((Xi.sepA_tests fun j => ((o s).rot (A, B) (V j), turnT R (f j))).2 (sp_turn R hf))
  have t2 := h.tiny s ((Xi.sepA_tests fun j => (V j, f j)).2 hf)
  refine (Xi.Tiny.add (Xi.Tiny.add t1 t2.neg) (n s A B hA hB R hR k V f hf)).congr fun i N => ?_
  rw [Xi.corrA_ofFn, Xi.corrA_ofFn]; ring

/-- **Leaf, core.** Words with ordered times have a smooth kernel. In the notes it follows from the bound of one field between states (Operators, Theorem 1; here
`OperatorBound`) and `H ≥ |𝐏|`. It is about the limit only.
[OA overlap_schedule_operators_dec26.md, proof of Lemma 2 (b), l.456-461: "the value is the integral of `∏ f_i` with `⟨Ω, φ_{V₁}(0) e^{-(x₂-x₁)₄H-i(𝐱₂-𝐱₁)𝐏} φ_{V₂}(0)
⋯ Ω⟩`, which is real analytic in the points with `x_{1,4} < x_{2,4} < ⋯`, by (a) and `H ≥ |𝐏|`"]
Its proof in Lean goes another way and uses `WordRotationO` (through `WordRotation`); so no proof of `WordRotationO` may use this statement. -/
def OrderedKernel (P : Programme) : Prop :=
  ∀ (s : Selection P.R) (k : ℕ), ∃ K : Kern k, (∀ V, ContDiffOn ℝ ∞ (fun x => K x V) Later) ∧
    ∀ V f, TimeOrdered f → s.S k V f = ∫ x : Fin k → E4, K x V * ∏ j, f j (x j)

/-- Half the difference of a label and its parity. -/
def oddL : Module.End ℂ Label := (1 / 2 : ℂ) • (LinearMap.id - lpar)

theorem oddL_apply (V : Label) : oddL V = V - evenPart V := by
  rw [odd_eq]; rfl

/-- Exchange of neighbours on the lattice, for labels without definite parity. -/
theorem exch_corr (cov : Covariant P.R) (p c : ℕ → ℕ) : Exch (fun i N _ V f => P.R.corr (p i) (c N) V f) oddL := by
  intro i N k a b ab V f
  have n : a ≠ b := fun e => by subst e; omega
  have m := multiA P.R
  -- words with parts of definite parity at `a` and `b`
  let W : Label → Label → Fin k → Label := fun x y => update (update V a x) b y
  have Wa : ∀ x y, W x y a = x := fun x y => by simp only [W]; rw [update_of_ne n, update_self]
  have Wb : ∀ x y, W x y b = y := fun x y => update_self ..
  have even : ∀ x y, lpar x = x ∨ lpar y = y → P.R.corr (p i) (c N) (W x y ∘ Equiv.swap a b) (f ∘ Equiv.swap a b) = P.R.corr (p i) (c N) (W x y) f := by
    intro x y h
    rw [corr_exchange (p i) (c N) ab (W x y) f (s := 1) fun U => ?_, one_mul]
    rw [one_smul, Wa, Wb]
    rcases h with h | h
    · have := Exchange.even_comm ((field_par cov (p i) (c N) (V := x) (f a) U).1 h) (P.R.field (p i) (c N) y (f b) U)
      rw [← neg_sub]; exact neg_mem this
    · exact Exchange.even_comm ((field_par cov (p i) (c N) (V := y) (f b) U).1 h) _
  have odd : ∀ x y, lpar x = -x → lpar y = -y → P.R.corr (p i) (c N) (W x y ∘ Equiv.swap a b) (f ∘ Equiv.swap a b) = -P.R.corr (p i) (c N) (W x y) f := by
    intro x y h h'
    rw [corr_exchange (p i) (c N) ab (W x y) f (s := -1) fun U => ?_, neg_one_mul]
    rw [Wa, Wb]
    exact Exchange.odd_comm ((field_par cov (p i) (c N) (V := y) (f b) U).2 h') ((field_par cov (p i) (c N) (V := x) (f a) U).2 h)
  -- linearity in the two labels, for any tests and any order
  have swapW : ∀ x y, W x y ∘ Equiv.swap a b = update (update (V ∘ Equiv.swap a b) b x) a y := fun x y => by
    funext j
    by_cases e : j = a
    · subst e; rw [Function.comp_apply, Equiv.swap_apply_left, Wb, update_self]
    · by_cases e' : j = b
      · subst e'; rw [Function.comp_apply, Equiv.swap_apply_right, Wa, update_of_ne e, update_self]
      · rw [Function.comp_apply, update_of_ne e, update_of_ne e', Function.comp_apply, Equiv.swap_apply_of_ne_of_ne e e']
        simp only [W]; rw [update_of_ne e', update_of_ne e]
  have l2 : ∀ x y y', P.R.corr (p i) (c N) (W x (y + y')) f = P.R.corr (p i) (c N) (W x y) f + P.R.corr (p i) (c N) (W x y') f := fun x y y' => m.addL _ _ _ _ _ b y y'
  have l1 : ∀ x x' y, P.R.corr (p i) (c N) (W (x + x') y) f = P.R.corr (p i) (c N) (W x y) f + P.R.corr (p i) (c N) (W x' y) f := fun x x' y => by
    simp only [W, update_comm n]; exact m.addL _ _ _ _ _ a x x'
  have r2 : ∀ x y y', P.R.corr (p i) (c N) (W x (y + y') ∘ Equiv.swap a b) (f ∘ Equiv.swap a b) =
      P.R.corr (p i) (c N) (W x y ∘ Equiv.swap a b) (f ∘ Equiv.swap a b) + P.R.corr (p i) (c N) (W x y' ∘ Equiv.swap a b) (f ∘ Equiv.swap a b) := fun x y y' => by
    simp only [swapW]; exact m.addL _ _ _ _ _ a y y'
  have r1 : ∀ x x' y, P.R.corr (p i) (c N) (W (x + x') y ∘ Equiv.swap a b) (f ∘ Equiv.swap a b) =
      P.R.corr (p i) (c N) (W x y ∘ Equiv.swap a b) (f ∘ Equiv.swap a b) + P.R.corr (p i) (c N) (W x' y ∘ Equiv.swap a b) (f ∘ Equiv.swap a b) := fun x x' y => by
    simp only [swapW, update_comm n.symm]; exact m.addL _ _ _ _ _ b x x'
  have po : ∀ U, lpar (oddL U) = -oddL U := fun U => by rw [oddL_apply]; exact par_odd U
  have pe : ∀ U, lpar (evenPart U) = evenPart U := par_even
  have sum : ∀ U, evenPart U + oddL U = U := fun U => by rw [oddL_apply]; abel
  have V0 : W (evenPart (V a) + oddL (V a)) (evenPart (V b) + oddL (V b)) = V := by
    rw [sum, sum]; simp only [W, update_eq_self]
  have V1 : (fun j => if j = a ∨ j = b then oddL (V j) else V j) = W (oddL (V a)) (oddL (V b)) := by
    funext j
    by_cases e : j = a
    · subst e; rw [Wa, if_pos (Or.inl rfl)]
    · by_cases e' : j = b
      · subst e'; rw [Wb, if_pos (Or.inr rfl)]
      · rw [if_neg (by tauto)]; simp only [W]; rw [update_of_ne e', update_of_ne e]
  beta_reduce
  rw [V1]
  conv_lhs => rw [← V0]
  conv_rhs => enter [1]; rw [← V0]
  rw [l1, l2, l2, r1, r2, r2, even _ _ (.inl (pe _)), even _ _ (.inl (pe _)), even _ _ (.inr (pe _)), odd _ _ (po _) (po _)]
  ring

/-- **`SeparatedWords`, `SmoothPoints` and the rotation of the functions, from the rotation of words and ordered kernels.** The functions `G` are made here. -/
theorem words_of_rotation (o : Selection P.R → Ops) (cov : Covariant P.R) (rot : WordRotation P o) (ord : OrderedKernel P) :
    ∃ G : Selection P.R → Points, SeparatedWords P ⟨o, G⟩ ∧ SmoothPoints (P := P) ⟨o, G⟩ ∧
      ∀ s k (A B : SL2), A.1 ∈ unitaryGroup (Fin 2) ℂ → B.1 ∈ unitaryGroup (Fin 2) ℂ → ∀ x x' : Fin k → E4, Injective x →
        (∀ j, euc (x' j) = A.1 * euc (x j) * B.1ᵀ) → ∀ V, G s k x' (fun j => (o s).rot (A, B) (V j)) = G s k x V := by
  have key : ∀ s : Selection P.R, ∀ k, ∃ G : Kern k, (∀ V, ContDiffOn ℝ ∞ (fun x => G x V) {x | Injective x}) ∧
      ∀ V f, Sp f → Tiny fun i N => P.R.corr (s.p i) (s.c N) V f - ∫ x : Fin k → E4, G x V * ∏ j, f j (x j) := fun s k => by
    have m : Multi fun i N _ V f => P.R.corr (s.p i) (s.c N) V f :=
      ⟨fun _ _ => (multiA P.R).addL _ _, fun _ _ => (multiA P.R).smulL _ _, fun _ _ => (multiA P.R).addR _ _, fun _ _ => (multiA P.R).smulR _ _⟩
    obtain ⟨K, hK, hS⟩ := ord s k
    refine glue m (local_all (exch_corr cov s.p s.c) hK (fun V f hf => ?_) fun A hA R hR => ⟨(o s).rot (A, 1), fun V f hf => ?_⟩)
    · rw [← hS V f hf]; exact tiny_of_iterLim (iterLim_S s V hf)
    · exact rot s A 1 hA (Submonoid.one_mem _) R hR k V f hf
  choose G smooth words using key
  refine ⟨fun s k => G s k, fun s k V f hf => words s k V f hf, fun s k V => smooth s k V, fun s k A B hA hB x x' hx hx' V => ?_⟩
  obtain ⟨R, hR⟩ := exists_rotation A B hA hB
  have xe : x' = fun j => R (x j) := funext fun j => euc_inj ((hx' j).trans (hR _).symm)
  have maps : ∀ y : Fin k → E4, Injective y → Injective fun j => R (y j) := fun y hy => R.injective.comp hy
  have s1 : ContinuousOn (fun y : Fin k → E4 => G s k (fun j => R (y j)) fun j => (o s).rot (A, B) (V j)) {y | Injective y} :=
    (smooth s k _).continuousOn.comp (continuous_pi fun j => R.continuous.comp (continuous_apply j)).continuousOn maps
  have s2 := (smooth s k V).continuousOn
  rw [xe]
  refine sub_eq_zero.1 (zero_of_sep (g := fun y => G s k (fun j => R (y j)) (fun j => (o s).rot (A, B) (V j)) - G s k y V) (s1.sub s2) (fun f hf => ?_) hx)
  simp only [sub_mul]
  rw [integral_sub (dens_int' s1 hf fun y hy => box_inj hf hy) (dens_int' s2 hf fun y hy => box_inj hf hy), sub_eq_zero,
    ← int_turn R (fun y => G s k y fun j => (o s).rot (A, B) (V j)) f]
  refine const_eq (words s k _ _ (sp_turn R hf)) ((Tiny.add (words s k V f hf) (rot s A B hA hB R hR k V f hf)).congr fun i N => ?_)
  ring

/-- The leaf `Ordered.SeparatedWordsO` from `SeparatedWords`: the words of ordered fields have the same limits. -/
theorem separatedWordsO {R' : Renormalization P.tr} {E : Euclid P} (h : Ordered.Near P.tr (Xi.corrA P.R) (Ordered.corrAO R')) (n : SeparatedWords P E) :
    Ordered.SeparatedWordsO P R' E := by
  intro s k V f hf
  refine (Xi.Tiny.add (h.tiny s ((Xi.sepA_tests fun j => (V j, f j)).2 hf)).neg (n s k V f hf)).congr fun i N => ?_
  rw [Xi.corrA_ofFn]; ring

/-- `Near` from the leaves that `Ordered.plain_of_ordered` uses for it. The proof is a part of that theorem; the leaves about words are not used. -/
theorem near_of_ordered {X : Xi.Auxiliary P} {D : Notes P.tr} {o : Ordered.Fields P} (h : OneMap.Renorm X D) (b : Ordered.ContactBounded D o)
    (many : Ordered.ManyFieldsO (o.notes D)) (mass : Ordered.MassComparisonO o.R o.z (o.notes D)) :
    Ordered.Near P.tr (Xi.corrA P.R) (Ordered.corrAO o.R) := by
  have hC := h.conventions
  have hz : ∀ i N V, D.z i N V 0 = 0 := fun i N V => (hC.linear i N V).map_zero
  have hs := fun i N V (c : ℂ) f => (hC.linear i N V).map_smul c f
  have many : FieldNodes.ManyFields D := Ordered.manyFields_of_words (D := o.notes D) hz b.zero.words many
  have mass : MassComparison P.R (tiedScalar P.R D) D := Ordered.massComparison_of_words (D := o.notes D) b.massive b.zero.words mass
  exact Ordered.near_mean (LatticeMap.vacuumNonzero P) hC.span b.massive (Ordered.bounded_mass (Ordered.tiedScalar_smul P.R D hs) hs mass (Ordered.bounded_many many))

/-- **Three present leaves from two core leaves.** There are functions `G` with `SeparatedWordsO`, `PointFunctions` and the clause `covariant` of `Rotations`.
`ParityIsLattice` fixes which map `o.par` is: `D(-1) = (-1)^b` in the notes. -/
theorem fields_of_rotation {R' : Renormalization P.tr} (h : Ordered.Near P.tr (Xi.corrA P.R) (Ordered.corrAO R')) (o : Selection P.R → Ops)
    (cov : Covariant P.R) (rot : WordRotationO P R' o) (ord : OrderedKernel P) :
    ∃ G : Selection P.R → Points, Ordered.SeparatedWordsO P R' ⟨o, G⟩ ∧ (ParityIsLattice (P := P) ⟨o, G⟩ → PointFunctions P ⟨o, G⟩) ∧
      ∀ s k (A B : SL2), A.1 ∈ unitaryGroup (Fin 2) ℂ → B.1 ∈ unitaryGroup (Fin 2) ℂ → ∀ x x' : Fin k → E4, Injective x →
        (∀ j, euc (x' j) = A.1 * euc (x j) * B.1ᵀ) → ∀ V, G s k x' (fun j => (o s).rot (A, B) (V j)) = G s k x V := by
  obtain ⟨G, sw, sm, co⟩ := words_of_rotation o cov (wordRotation_of_ordered h rot) ord
  exact ⟨G, separatedWordsO h sw, fun par => pointFunctions sw sm cov par, co⟩

end LatticeDag.Split
