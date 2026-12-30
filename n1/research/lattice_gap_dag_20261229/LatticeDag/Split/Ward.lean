import LatticeDag.Split.Descend
import LatticeDag.Split.Ring.Neutral
import LatticeDag.Ordered.Large
import LatticeDag.Energy.Flux
import LatticeDag.Energy.Odd

/-!
# One leaf for the supercurrents

The hypotheses of `final_of_small` are the halves of the two statements below for the currents `J` (`WardHalf.lean`). The halves for `J̄` follow from them, so the two statements are theorems now.

`WardBeside`: the flux of a supercurrent through a shell around one field, beside a word, is the variation of the field plus a number times the word. Nothing is assumed on the vacuum energy.
`OuterDecay`: at zero vacuum energy the flux around one field alone is small for a suitable cutoff function. This is a statement about two fields.

Three former leaves are theorems now:

* `conservedBeside_of_ward`: `Energy.ConservedBeside`, by comparing two cutoff functions;
* `descends_of_ward`: `Construct.VariationDescends`;
* `euclideanWardO_of_ward`: `Ordered.EuclideanWardO`, with `OuterDecay`.

OA is `n1/research/overlap_adjoint_20261205`.
-/

noncomputable section

open scoped Topology SchwartzMap
open MeasureTheory Filter Set GoT GoT.Theory LatticeGap LatticeGap.Xi Function
open LatticeDag.FieldNodes LatticeDag.BoundsSplit LatticeDag.Xi

namespace LatticeDag.Ordered

variable {P : Programme} {R' : Renormalization P.tr} {n : Names}

/-! ## The two leaves -/

/-- `F` is one near `g` and vanishes near the other fields. The same conditions as in `Xi.Ward`. -/
structure Plateau (g F : Test) (l : List Test) : Prop where
  sep : SepA (g :: l)
  cpt : HasCompactSupport F
  one : ∃ O, IsOpen O ∧ tsupport g ⊆ O ∧ ∀ x ∈ O, F x = 1
  away : ∀ f ∈ l, Disjoint (tsupport F) (tsupport f)

/-- The flux of the current `J` through the shell where `F` falls from one to zero, around `V(g)`, beside the word `l`: `ω(J_μ(∂_μ F) V(g) l)` on one lattice. -/
def flux (R' : Renormalization P.tr) (s : Selection P.R) (J : Fin 4 → Label) (V : Label) (g F : Test) (l : Word Label) (i N : ℕ) : ℂ :=
  ∑ μ, corrAO R' (s.p i) (s.c N) ((J μ, partialT μ F) :: (V, g) :: l)

/-- The flux of one current is the variation `δ` of the field, plus a number that does not depend on the cutoff function `F` and on the word `l`. -/
def FluxIsVariation (P : Programme) (R' : Renormalization P.tr) (J : Fin 4 → Label) (δ : Module.End ℂ Label) : Prop :=
  ∀ (s : Selection P.R) (V : Label) (g : Test), ∃ c : ℂ, ∀ (F : Test) (l : Word Label), Plateau g F (tests l) →
    Tiny fun i N => flux R' s J V g F l i N - (corrAO R' (s.p i) (s.c N) ((δ V, g) :: l) + c * corrAO R' (s.p i) (s.c N) l)

/-- **Leaf, core.** The Ward identity of both supercurrents, for every field beside every word. There is no premise on the vacuum energy.
[OA overlap_schedule_symmetry_dec26.md, Theorem 1, l.92-105: "Nothing is assumed on the vacuum energy. For each `w̄` there are unique linear maps `Q_α, Q̄_α̇ : 𝒬_w̄ → 𝒬_{w̄+1/2}` ... such that for all
`V ∈ 𝒱_w̄`, all `g` and all words `W` away from `supp g` ... `ω(q_α Ō(V;g) W) = ω(Ō(Q_α V;g) W) + c_α(V;g) ω(W)` ... and the mirror of the second line. The numbers `c` are the values of the left sides
for `W=1`."; (1), l.80-90: `q_α E = J_{μα}(∂_μ f) E` with `f` one near the supports of `E` and away from the other factors: "They do not depend on `f` beside other fields, by Lemma 1."]
The fields are centered, so the word `l = []` gives the number `c`. That `c` does not depend on `F` is Lemma 1 (a), the conservation of the current; it is part of the claim (`conservedO_of_ward`).
For `l = []` the leaf says that the flux converges along every selection, so the trajectory is thinned as for `SeparatedWordsO`. The note has gluino mass 0; `MassComparisonO` is the step to `P.tr`.
The note has maps on classes of labels and one pair of sequences. The list `n` has one `δ` on labels for all selections. On a trajectory that is thinned until all words converge, all selections have the same
limits, so the same `Q_α`, and any lift of `Q_α` to labels serves. `P.tr` may be thinned in the root. -/
def WardBeside (P : Programme) (R' : Renormalization P.tr) (n : Names) : Prop :=
  ∀ α, FluxIsVariation P R' (fun μ => n.J μ α) (n.δ α) ∧ FluxIsVariation P R' (fun μ => n.Jb μ α) (n.δb α)

/-- For each field there are cutoff functions with arbitrarily small flux of the current `J`, if the vacuum energy is zero. -/
def SmallFlux (P : Programme) (R' : Renormalization P.tr) (J : Fin 4 → Label) : Prop :=
  ∀ s : Selection P.R, EnergyZero (P.limit s).T → ∀ (V : Label) (g : Test), HasCompactSupport g → ∀ ε : ℝ, 0 < ε →
    ∃ F, Plateau g F [] ∧ ∀ᶠ i in atTop, ∀ᶠ N in atTop, ‖flux R' s J V g F [] i N‖ < ε

/-- **Leaf, core.** At zero vacuum energy the numbers `c` of `WardBeside` are zero. It is a statement about two fields, a current and `V`.
[OA overlap_schedule_symmetry_dec26.md, Theorem 2, l.109-114: "Let the vacuum energy `e` of the older functional on the same sequences be zero. (a) If `f=1` near all supports of a word `F`, then
`ω(q_α F) = ω(q̄_α̇ F) = ... = 0`. So the numbers `c` in (2) are zero"]
The note has it for every `f`; here one `F` for each `ε` is asked, for example with a large shell. `EnergyZero` speaks only about the flux around the current itself.
It is meant for limit theories with `Chosen` and `Named`. That `EnergyZero` implies the `e = 0` of the note is not in the note, and it is not needed:
on the trajectory of the root `e = 0` holds by the choice of the periods, `Energy.Choice` [OA overlap_vacuum_energy_zero_dec26.md, Proposition 1]. -/
def OuterDecay (P : Programme) (R' : Renormalization P.tr) (n : Names) : Prop :=
  ∀ α, SmallFlux P R' (fun μ => n.J μ α) ∧ SmallFlux P R' fun μ => n.Jb μ α

/-! ## Words on one lattice -/

theorem Plateau.nil {g F : Test} {l : List Test} (h : Plateau g F l) : Plateau g F [] :=
  ⟨⟨by simpa using h.sep.1 g (by simp), by simp⟩, h.cpt, h.one, by simp⟩

theorem exists_plateau {g : Test} {l : List Test} (h : SepA (g :: l)) : ∃ F, Plateau g F l :=
  let ⟨F, a, b, c⟩ := RingSplit.cut_away h
  ⟨F, h, a, b, c⟩

theorem corrAO_nil (i N : ℕ) : corrAO R' i N [] = 1 := by
  simpa [corrAO] using expect_const (LatticeMap.vacuumNonzero P i N) 1

/-- The mean value of one centered field is zero on each lattice. -/
theorem corrAO_single (i N : ℕ) (V : Label) (f : Test) : corrAO R' i N [(V, f)] = 0 := by
  have e : (fun U => (List.map (fun p : Label × Test => fieldAO R' i N p.1 p.2 U) [(V, f)]).prod) =
      (fun U => order (R'.smear i N V f U)) + fun _ => algebraMap ℂ _ (-meanO R' i N V f) := by
    funext U
    simp only [List.map_cons, List.map_nil, List.prod_singleton, Pi.add_apply, map_neg, ← sub_eq_add_neg]
    rfl
  rw [corrAO, e, Compact.expect_add _ _ (good_order (Compact.good_smear _ i N V f)) (Compact.good_const _), expect_const (LatticeMap.vacuumNonzero P i N)]
  exact add_neg_cancel _

theorem fieldAO_add_right (i N : ℕ) (V : Label) (f g : Test) : fieldAO R' i N V (f + g) = fieldAO R' i N V f + fieldAO R' i N V g := by
  have m : meanO R' i N V (f + g) = meanO R' i N V f + meanO R' i N V g := by
    unfold meanO
    rw [Compact.smear_add_right]
    simp only [Pi.add_apply, map_add]
    exact Compact.expect_add _ _ (good_order (Compact.good_smear R' i N V f)) (good_order (Compact.good_smear R' i N V g))
  funext U
  simp only [fieldAO, m, Compact.smear_add_right, Pi.add_apply, map_add]
  abel

theorem good_word (i N : ℕ) (l : Word Label) : (fun U => (l.map fun p => fieldAO R' i N p.1 p.2 U).prod) ∈ Compact.Good (P.tr.size i N) := by
  induction l with
  | nil => simpa using Compact.good_const (n := P.tr.size i N) 1
  | cons p l ih => simpa using Compact.good_mul (good_fieldAO R' i N p.1 p.2) ih

/-- A word is additive in the first test function. -/
theorem corrAO_add_test (i N : ℕ) (V : Label) (f g : Test) (l : Word Label) :
    corrAO R' i N ((V, f + g) :: l) = corrAO R' i N ((V, f) :: l) + corrAO R' i N ((V, g) :: l) := by
  unfold corrAO
  rw [← Compact.expect_add _ _ (good_word i N ((V, f) :: l)) (good_word i N ((V, g) :: l))]
  congr 1
  funext U
  simp only [List.map_cons, List.prod_cons, fieldAO_add_right, Pi.add_apply, add_mul]

/-! ## Conservation -/

/-- A cutoff function stays one after adding a test function away from all fields. -/
theorem Plateau.add {g F h : Test} {l : List Test} (p : Plateau g F l) (hs : SepA (h :: g :: l)) : Plateau g (F + h) l := by
  obtain ⟨ch, dh, -⟩ := RingSplit.sepA_cons.1 hs
  have sub : tsupport (F + h : Test) ⊆ tsupport F ∪ tsupport h := by
    refine closure_minimal (fun x hx => ?_) ((isClosed_tsupport _).union (isClosed_tsupport _))
    by_contra k
    rw [Set.mem_union, not_or] at k
    exact hx (by simp [image_eq_zero_of_nmem_tsupport k.1, image_eq_zero_of_nmem_tsupport k.2])
  obtain ⟨O, oO, sO, o⟩ := p.one
  refine ⟨p.sep, (p.cpt.isCompact.union ch.isCompact).of_isClosed_subset (isClosed_tsupport _) sub,
    ⟨O ∩ (tsupport h)ᶜ, oO.inter (isClosed_tsupport _).isOpen_compl, fun x hx => ⟨sO hx, fun hx' => Set.disjoint_left.1 (dh g (by simp)) hx' hx⟩, fun x hx => ?_⟩,
    fun f hf => Set.disjoint_of_subset_left sub (Set.disjoint_union_left.2 ⟨p.away f hf, dh f (by simp [hf])⟩)⟩
  have : h x = 0 := image_eq_zero_of_nmem_tsupport hx.2
  simp [o x hx.1, this]

/-- **Conservation beside words, for ordered fields.** For the empty word it is the centering. For a word that begins with `V(g)` compare the cutoff functions `F` and `F + h`.
[OA overlap_schedule_symmetry_dec26.md, proof of Lemma 1 (a): it compares `f` and `f + h` for `Θ` (l.191-193); for the supercurrents it cites (7) of Both deletions, and Generation, Corollary 1 (b), for all words (l.187-195)] -/
theorem conservedO_of_ward {J : Fin 4 → Label} {δ : Module.End ℂ Label} (d : FluxIsVariation P R' J δ) (s : Selection P.R) (h : Test) (w : Word Label)
    (hs : SepA (h :: tests w)) : Tiny fun i N => ∑ μ, corrAO R' (s.p i) (s.c N) ((J μ, partialT μ h) :: w) := by
  rcases w with _ | ⟨⟨V, g⟩, l⟩
  · intro ε ε0
    simp [corrAO_single, ε0]
  · obtain ⟨F, p⟩ := exists_plateau (RingSplit.sepA_cons.1 hs).2.2
    obtain ⟨c, hc⟩ := d s V g
    refine ((hc (F + h) l (p.add hs)).add (hc F l p).neg).congr fun i N => ?_
    have e : flux R' s J V g (F + h) l i N = flux R' s J V g F l i N + ∑ μ, corrAO R' (s.p i) (s.c N) ((J μ, partialT μ h) :: (V, g) :: l) := by
      simp only [flux, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [← corrAO_add_test]
      simp only [partialT, map_add]
    rw [e]; ring

/-- **The former leaf `Energy.ConservedBeside`.** -/
theorem conservedBeside_of_ward (near : Near P.tr (corrA P.R) (corrAO R')) (w : WardBeside P R' n) : Energy.ConservedBeside P n := by
  intro s α h l hs
  have t := Energy.tiny_sum Finset.univ fun μ _ => near.tiny s (l := (n.Jb μ α, partialT μ h) :: l) (Energy.sepA_front (Energy.partialT_supp μ h) hs)
  refine ((conservedO_of_ward (w α).2 s h l hs).add t).congr fun i N => ?_
  rw [Finset.sum_sub_distrib]; ring

/-! ## The variation of a null label -/

theorem tiny_wordsO {E : Euclid P} (words : SeparatedWordsO P R' E) (s : Selection P.R) (B : Built s.S (E.G s) (E.o s) (P.limit s)) {w : Word Label}
    (hw : SepA (tests w)) : Tiny fun i N => corrAO R' (s.p i) (s.c N) w - omegaOf (kernelOf (E.G s) (P.limit s) B.onto) (rd s w) := by
  have hs : Sp fun j => (w.get j).2 := (sepA_tests w.get).1 (by rwa [List.ofFn_get])
  have q : rd s w = List.ofFn fun j => ((P.limit s).read (w.get j).1, (w.get j).2) := by
    conv_lhs => rw [rd, ← List.ofFn_get w, List.map_ofFn]
    rfl
  have e : omegaOf (kernelOf (E.G s) (P.limit s) B.onto) (rd s w) =
      ∫ x : Fin w.length → GoT.E4, E.G s w.length x (fun j => (w.get j).1) * ∏ j, (w.get j).2 (x j) := by
    rw [q, OneMap.rep_omegaOf _ _ (fun j => ((P.limit s).read (w.get j).1, (w.get j).2)) hs]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : Function.Injective x
    · exact congrArg (· * _) (kernel_read B hx fun j => (w.get j).1)
    · simp only [prod_noninj hs hx, mul_zero]
  have c : ∀ i N, corrAO R' i N w = corrAO R' i N (List.ofFn fun j => ((w.get j).1, (w.get j).2)) := fun i N => by
    congr 1; exact (List.ofFn_get w).symm
  simp only [e]
  exact (words s _ _ _ hs).congr fun i N => by rw [← c]

theorem tiny_const {c : ℂ} (h : Tiny fun _ _ => c) : c = 0 := (iterLim_const c).unique (iterLim_of_tiny h (iterLim_const c))

/-- One selection with a reconstructed theory. -/
theorem null_of_flux {E : Euclid P} (words : SeparatedWordsO P R' E) {J : Fin 4 → Label} {δ : Module.End ℂ Label} (d : FluxIsVariation P R' J δ)
    (s : Selection P.R) (B : Built s.S (E.G s) (E.o s) (P.limit s)) (cl : Clauses (P.limit s).T (kernelOf (E.G s) (P.limit s) B.onto))
    {V : Label} (hV : V ∈ null (E.G s)) : δ V ∈ null (E.G s) := by
  have r := OneMap.rep_omegaOf (kernelOf (E.G s) (P.limit s) B.onto)
  have tw := fun {w} => tiny_wordsO (R' := R') words s B (w := w)
  set ω := omegaOf (kernelOf (E.G s) (P.limit s) B.onto)
  have rV : (P.limit s).read V = 0 := by rwa [← LinearMap.mem_ker, B.ker]
  rw [← B.ker, LinearMap.mem_ker]
  by_contra ne
  obtain ⟨g, l, hs, nz⟩ := separating cl r _ ne
  obtain ⟨l, rfl⟩ := lift_word (s := s) B.onto l
  have hs' : SepA (g :: tests l) := by
    have : tests (((P.limit s).read (δ V), g) :: rd s l) = g :: tests l := by change g :: tests (rd s l) = _; rw [tests_rd]
    rwa [this] at hs
  obtain ⟨F, pl⟩ := exists_plateau hs'
  have small : ∀ m : Word Label, Plateau g F (tests m) → Tiny (flux R' s J V g F m) := by
    intro m pm
    refine Energy.tiny_sum _ fun μ _ => ?_
    have t := tw (w := (J μ, partialT μ F) :: (V, g) :: m) (RingSplit.sep_flux pm.sep pm.cpt pm.one pm.away μ)
    have z : ω (rd s ((J μ, partialT μ F) :: (V, g) :: m)) = 0 := by
      have := (rules cl r).label [((P.limit s).read (J μ), partialT μ F)] (rd s m) 0 0 1 g (by
        change SepA (partialT μ F :: g :: tests (rd s m)); rw [tests_rd]; exact RingSplit.sep_flux pm.sep pm.cpt pm.one pm.away μ)
      rw [rd_cons, rd_cons, rV]
      simpa using this
    rw [z] at t
    exact t.congr fun i N => sub_zero _
  obtain ⟨c, hc⟩ := d s V g
  have c0 : c = 0 := tiny_const (((small [] pl.nil).add (hc F [] pl.nil).neg).congr fun i N => by rw [corrAO_single, corrAO_nil]; ring)
  subst c0
  have t0 : Tiny fun i N => corrAO R' (s.p i) (s.c N) ((δ V, g) :: l) := ((small l pl).add (hc F l pl).neg).congr fun i N => by ring
  have : Tiny fun _ _ => ω (rd s ((δ V, g) :: l)) := (t0.add (tw (w := (δ V, g) :: l) hs').neg).congr fun i N => by ring
  exact nz (tiny_const this)

/-- **The former leaf `Construct.VariationDescends`.** `WardBeside` does not mention `P.limit`, so the theorem can be used before the limit theories are named. -/
theorem descends_of_ward {E : Euclid P} (words : SeparatedWordsO P R' E) (f : LatticeFacts P E) (built : ∀ s, ∃ M, Built s.S (E.G s) (E.o s) M) (w : WardBeside P R' n) :
    Construct.VariationDescends E n := by
  intro s α V hV
  choose l B using built
  exact null_of_flux (P := NameList.withLimit P l) (R' := R') (E := ⟨E.o, E.G⟩) words (w α).1 s (B s) (clauses (f.points s) (f.trans s) (f.rot s) (f.der s) (B s)) hV

/-! ## The Ward identity of the limits -/

theorem iterLim_sum {ι : Type*} (t : Finset ι) {F : ι → ℕ → ℕ → ℂ} {c : ι → ℂ} (h : ∀ a ∈ t, IterLim (F a) (c a)) :
    IterLim (fun i N => ∑ a ∈ t, F a i N) (∑ a ∈ t, c a) := by
  classical
  choose! b h1 h2 using h
  refine ⟨fun i => ∑ a ∈ t, b a i, ?_, tendsto_finset_sum _ h2⟩
  filter_upwards [(Filter.eventually_all_finset t).2 h1] with i hi
  exact tendsto_finset_sum _ hi

/-- At zero vacuum energy the number is zero. -/
theorem flux_of_decay {J : Fin 4 → Label} {δ : Module.End ℂ Label} (d : FluxIsVariation P R' J δ) (o : SmallFlux P R' J) (s : Selection P.R)
    (e0 : EnergyZero (P.limit s).T) (V : Label) (g F : Test) (l : Word Label) (p : Plateau g F (tests l)) :
    Tiny fun i N => flux R' s J V g F l i N - corrAO R' (s.p i) (s.c N) ((δ V, g) :: l) := by
  obtain ⟨c, hc⟩ := d s V g
  have c0 : c = 0 := by
    refine tiny_const fun ε ε0 => ?_
    obtain ⟨F', p', h⟩ := o s e0 V g (p.sep.1 g (by simp)) (ε / 2) (half_pos ε0)
    filter_upwards [h, hc F' [] p' (ε / 2) (half_pos ε0)] with i a b
    filter_upwards [a, b] with N a b
    rw [corrAO_single, corrAO_nil, zero_add, mul_one] at b
    calc ‖c‖ = ‖flux R' s J V g F' [] i N - (flux R' s J V g F' [] i N - c)‖ := by rw [sub_sub_cancel]
      _ ≤ _ := norm_sub_le _ _
      _ < ε := by linarith
  subst c0
  exact (hc F l p).congr fun i N => by ring

theorem ward_of_flux {s : Selection P.R} {J : Fin 4 → Label} {δ : Module.End ℂ Label} (onto : Surjective (P.limit s).read) (e0 : EnergyZero (P.limit s).T)
    (d : FluxIsVariation P R' J δ) (o : SmallFlux P R' J) {j : Fin 4 → (P.limit s).T.L} {v : Module.End ℂ (P.limit s).T.L}
    (hj : ∀ μ, (P.limit s).read (J μ) = j μ) (hv : ∀ V, (P.limit s).read (δ V) = v ((P.limit s).read V))
    {q e : ℕ → ℕ} {ω : Word (P.limit s).T.L → ℂ} (hq : StrictMono q) (he : StrictMono e) (h : IsLimitAO s R' q e ω) : Ward (P.limit s).T ω j v := by
  intro V g F l hs hF one away
  obtain ⟨l, rfl⟩ := lift_word (s := s) onto l
  obtain ⟨V, rfl⟩ := onto V
  rw [tests_rd] at away
  have hs' : SepA (g :: tests l) := by
    have : tests (((P.limit s).read V, g) :: rd s l) = g :: tests l := by change g :: tests (rd s l) = _; rw [tests_rd]
    rwa [this] at hs
  have lim1 : IterLim (fun i N => flux R' s J V g F l (q i) (e N)) (∑ μ, ω ((j μ, partialT μ F) :: ((P.limit s).read V, g) :: rd s l)) := by
    refine iterLim_sum _ fun μ _ => ?_
    have := h ((J μ, partialT μ F) :: (V, g) :: l) (RingSplit.sep_flux hs' hF one away μ)
    rw [← hj μ]; exact this
  have lim2 : IterLim (fun i N => corrAO R' (s.p (q i)) (s.c (e N)) ((δ V, g) :: l)) (ω ((v ((P.limit s).read V), g) :: rd s l)) := by
    rw [← hv]; exact h ((δ V, g) :: l) hs'
  exact eq_of_tiny lim1 lim2 ((flux_of_decay d o s e0 V g F l ⟨hs', hF, one, away⟩).sub hq he)

/-- **The former leaf `Ordered.EuclideanWardO`**, for limit theories with the names `n`. -/
theorem euclideanWardO_of_ward (named : Named P n) (w : WardBeside P R' n) (o : OuterDecay P R' n) : EuclideanWardO P R' := fun s onto e0 _ _ _ hq he h α =>
  ⟨ward_of_flux onto e0 (w α).1 (o α).1 (fun μ => (named s).J μ α) ((named s).δ α) hq he h,
   ward_of_flux onto e0 (w α).2 (o α).2 (fun μ => (named s).Jb μ α) ((named s).δb α) hq he h⟩

end LatticeDag.Ordered
