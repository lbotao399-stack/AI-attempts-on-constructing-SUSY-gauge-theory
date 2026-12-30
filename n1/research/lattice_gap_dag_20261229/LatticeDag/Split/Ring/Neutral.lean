import LatticeDag.Split.Ring.Euclid
import Mathlib.Tactic.NoncommRing

/-!
# The charge modulo four, and the exactness of neutral scalars

`LatticeCharge` is a statement about lattice words only. `exists_charge` gives from it a symmetry of the vacuum expectation
values of every limit theory. `ScalarExact` has no charge in it. `neutralExact` puts the two together to the present leaf.
-/

noncomputable section

open scoped SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeGap.Xi Function
open LatticeDag.FieldNodes LatticeDag.Xi LatticeDag.Ring

namespace LatticeDag.RingSplit

variable {P : Programme} {E : Euclid P} {n : Names}

/-- `c = i^charge` on the labels. A gluino of the plus type has the charge one, of the minus type the charge minus one. -/
structure IsCharge {P : Programme} (X : Xi.Auxiliary P) (E : Euclid P) (n : Names) (c : Module.End ℂ Label) : Prop where
  order : ∀ V, c (c (c (c V))) = V
  dim : ∀ k, ∀ V ∈ Label.dim k, c V ∈ Label.dim k
  rot : ∀ (s : Selection P.R) g V, (P.limit s).read (c ((E.o s).rot g V)) = (P.limit s).read ((E.o s).rot g (c V))
  φ : ∀ s : Selection P.R, (P.limit s).read (c n.φ) = -(P.limit s).read n.φ
  Jb : ∀ (s : Selection P.R) μ α, (P.limit s).read (c (n.Jb μ α)) = I • (P.limit s).read (n.Jb μ α)
  words : ∀ (s : Selection P.R) (l : Word Label), SepA (tests l) →
    Tiny fun i N => corr0 X (s.p i) (s.c N) (l.map fun p => (c p.1, p.2)) - corr0 X (s.p i) (s.c N) l

/-- **Leaf, core.** The charge modulo four on the lattice: the renormalized fields keep it, and words of a charge that is not zero
modulo four vanish. There is one operation for all limit theories. `OA` is `n1/research/overlap_adjoint_20261205`.
[OA `overlap_schedule_charge_equivariance_dec27.md`, lines 127-129, Theorem] "Let the labels `O_i` be local polynomials of the charges `q_i` modulo four. All terms of the
exponent in Products §2, for each set `A` of labels and at each level, have the charge `Σ_{i∈A} q_i` modulo four. A number that belongs to `A` is zero unless this charge is zero."
[OA `overlap_schedule_axial_anomaly_dec27.md`, line 74] "So `ω_{d,N}(E^{(q)})=0` for `q ∉ 4ℤ`, and the classes `ν=k≠0` have vacuum density zero."
Physics input: the chiral symmetry of the overlap operator, broken to `ℤ₄` by the zero modes. No estimate. The clauses `order`, `dim` are choices of `c`; `rot`, `φ`, `Jb` are
readings of the named fields; `words` is the theorem (on the lattice the difference is zero, the statement asks less). It is at mass zero, as in the notes, for the fields `X.R0`:
a mass breaks the charge. The words of `P.R` have the same limits by `Xi.MassZero`, which is proved from `MassComparisonO`.
Not empty: with a list of names whose `φ` is not the zero field, `c` is not the identity. -/
def LatticeCharge {P : Programme} (X : Xi.Auxiliary P) (E : Euclid P) (n : Names) : Prop := ∃ c, IsCharge X E n c

/-- A closed scalar of dimension at most six is a multiple of `φ` and a variation. No charge occurs here. **Not a core leaf**: `Scalar.lean` has it from
`ShortDistanceFrame` and a routine leaf. [OA `overlap_chiral_ring_relation_dec27.md`, §5, lines 308-393] proves the part of charge zero. With the charge two the free
cohomology has one more class `S = tr λ^α λ_α`, and `φ` tends to it. -/
def ScalarExact (P : Programme) : Prop := ∀ s, EnergyZero (P.limit s).T → FieldInjective (P.limit s).T → CurlExact (P.limit s).T →
  ∀ V ∈ (P.limit s).T.dim 12, (∀ g, (P.limit s).T.rot g V = V) → (P.limit s).T.δb 0 V = 0 →
    ∃ (a : ℂ), ∃ Y ∈ (P.limit s).T.dim 11, (P.limit s).T.LeftScalar 1 Y ∧ V = a • (P.limit s).T.φ + (P.limit s).T.δb 0 Y

/-! ## Words -/

theorem sepA_cons {f : Test} {l : List Test} :
    SepA (f :: l) ↔ HasCompactSupport f ∧ (∀ f' ∈ l, Disjoint (tsupport f) (tsupport f')) ∧ SepA l := by
  simp only [SepA, List.forall_mem_cons, List.pairwise_cons]; tauto

theorem away_open (l : List Test) : IsOpen {x | ∀ f ∈ l, x ∉ tsupport f} := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.forall_mem_cons, Set.setOf_and]
    exact (isClosed_tsupport _).isOpen_compl.inter ih

/-- A function that is one near the support of `g` and vanishes at the other fields. -/
theorem cut_away {g : Test} {l : List Test} (h : SepA (g :: l)) :
    ∃ F : Test, HasCompactSupport F ∧ (∃ O, IsOpen O ∧ tsupport g ⊆ O ∧ ∀ x ∈ O, F x = 1) ∧ ∀ f ∈ l, Disjoint (tsupport F) (tsupport f) := by
  obtain ⟨a, b, c⟩ := sepA_cons.1 h
  obtain ⟨F, c, s, o, -⟩ := GoT.Band.exists_cutoff a.isCompact (away_open l) fun x hx f hf => Set.disjoint_left.1 (b f hf) hx
  obtain ⟨O, hO, k, z⟩ := eventually_nhdsSet_iff_exists.1 o
  exact ⟨F, c, ⟨O, hO, k, z⟩, fun f hf => Set.disjoint_left.2 fun x hx => s hx f hf⟩

theorem sep_flux {g F : Test} {l : List Test} (s : SepA (g :: l)) (c : HasCompactSupport F)
    (o : ∃ O, IsOpen O ∧ tsupport g ⊆ O ∧ ∀ x ∈ O, F x = 1)
    (d : ∀ f ∈ l, Disjoint (tsupport F) (tsupport f)) (μ : Fin 4) : SepA (partialT μ F :: g :: l) := by
  refine sepA_cons.2 ⟨c.of_isClosed_subset (isClosed_tsupport _) (partial_support μ F), fun f hf => ?_, s⟩
  rcases List.mem_cons.1 hf with rfl | hf
  · obtain ⟨O, hO, s, one⟩ := o
    exact (partial_away hO one).mono_right s
  · exact (d f hf).mono_left (partial_support μ F)

section
variable {T : Theory} {ω : Word T.L → ℂ} (R : Rules T SepA ω)
include R

theorem w_add {V W : T.L} {g : Test} {l : Word T.L} (s : SepA (g :: tests l)) :
    ω ((V + W, g) :: l) = ω ((V, g) :: l) + ω ((W, g) :: l) := by
  simpa using R.label [] l V W 1 g s

theorem w_zero {g : Test} {l : Word T.L} (s : SepA (g :: tests l)) : ω ((0, g) :: l) = 0 := by
  have := w_add R (V := 0) (W := 0) s
  rw [add_zero] at this
  linear_combination -this

theorem w_smul {V : T.L} (c : ℂ) {g : Test} {l : Word T.L} (s : SepA (g :: tests l)) :
    ω ((c • V, g) :: l) = c * ω ((V, g) :: l) := by
  have := R.label [] l V 0 c g s
  simp only [List.nil_append, add_zero] at this
  rw [this, w_zero R s, add_zero]

/-- Labels are equal if they agree in all words. -/
theorem w_ext (sep : ∀ V : T.L, V ≠ 0 → ∃ (g : Test) (l : Word T.L), SepA (tests ((V, g) :: l)) ∧ ω ((V, g) :: l) ≠ 0) {V W : T.L}
    (h : ∀ g l, SepA (tests ((V, g) :: l)) → ω ((V, g) :: l) = ω ((W, g) :: l)) : V = W := by
  by_contra n
  obtain ⟨g, l, s, ne⟩ := sep (V - W) (sub_ne_zero.2 n)
  have e := R.label [] l W (V - W) 1 g s
  simp only [List.nil_append, one_smul, one_mul, add_sub_cancel] at e
  rw [h g l s] at e
  exact ne (by linear_combination -e)

/-- **The rule for the variation.** If a symmetry of the words multiplies the current by `k`, it multiplies the variation by `k`. -/
theorem charge_var (sep : ∀ V : T.L, V ≠ 0 → ∃ (g : Test) (l : Word T.L), SepA (tests ((V, g) :: l)) ∧ ω ((V, g) :: l) ≠ 0)
    {J : Fin 4 → T.L} {δ : Module.End ℂ T.L} (w : Ward T ω J δ) {ch : Module.End ℂ T.L} (onto : Surjective ch)
    (inv : ∀ l : Word T.L, SepA (tests l) → ω (l.map fun p => (ch p.1, p.2)) = ω l) {k : ℂ} (hJ : ∀ μ, ch (J μ) = k • J μ)
    (V : T.L) : ch (δ V) = k • δ (ch V) := by
  refine w_ext R sep fun g l s => ?_
  have hs : SepA (g :: tests l) := s
  obtain ⟨m, rfl⟩ : ∃ m : Word T.L, l = m.map fun p => (ch p.1, p.2) := by
    choose j hj using onto
    refine ⟨l.map fun p => (j p.1, p.2), ?_⟩
    rw [List.map_map]; exact (List.map_id'' (fun p => by simp [hj]) l).symm
  have tm : tests (m.map fun p => (ch p.1, p.2)) = tests m := by simp [tests, List.map_map, Function.comp_def]
  rw [tm] at hs
  obtain ⟨F, c, o, d⟩ := cut_away hs
  have a := w V g F m hs c o d
  have b := w (ch V) g F (m.map fun p => (ch p.1, p.2)) (show SepA (g :: tests _) by rwa [tm]) c o (by rwa [tm])
  have e1 := inv ((δ V, g) :: m) hs
  rw [List.map_cons] at e1
  rw [w_smul R k (by rwa [tm]), ← b, e1, ← a, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have sf := sep_flux hs c o d μ
  have e2 := inv ((J μ, partialT μ F) :: (V, g) :: m) sf
  rw [List.map_cons, List.map_cons] at e2
  rw [← e2]
  simp only [hJ]
  exact w_smul R k (show SepA (partialT μ F :: g :: tests _) by rwa [tm])

end

/-! ## The symmetry of the limit theories -/

/-- The kernels are invariant if the words are. -/
theorem kernel_inv {T : Theory} {K : Ker T.L} (h : Clauses T K) {ω : Word T.L → ℂ} (r : Rep K ω) {ch : Module.End ℂ T.L}
    (inv : ∀ l : Word T.L, SepA (tests l) → ω (l.map fun p => (ch p.1, p.2)) = ω l) {k : ℕ} (V : Fin k → T.L) {x : Fin k → E4}
    (hx : Injective x) : K k x (fun j => ch (V j)) = K k x V := by
  refine sub_eq_zero.1 (zero_of_smeared (g := fun x => K k x (fun j => ch (V j)) - K k x V)
    ((h.smooth k _).continuousOn.sub (h.smooth k _).continuousOn) (fun f hf => ?_) hx)
  simp only [sub_mul]
  rw [integral_sub (dens_integrable h _ hf) (dens_integrable h _ hf), sub_eq_zero]
  have e := inv (List.ofFn fun j => (V j, f j)) ((sepA_tests _).2 hf)
  rw [List.map_ofFn] at e
  exact ((r k (fun j => (ch (V j), f j)) hf).symm.trans e).trans (r k (fun j => (V j, f j)) hf)

/-- **The charge of the limit theories.** -/
theorem exists_charge (l : LatticeFacts P E) (c : ClosedLeaves) (chosen : Chosen P E) (words : SeparatedWords P E) (named : Named P n)
    (ward : EuclideanWard P) {X : Xi.Auxiliary P} (zero : MassZero X) {q : Module.End ℂ Label} (C : IsCharge X E n q) (s : Selection P.R) (e0 : EnergyZero (P.limit s).T) :
    ∃ ch, ChargeSymmetry (P.limit s).T ch ∧ ∀ V, (P.limit s).read (q V) = ch ((P.limit s).read V) := by
  have B := built l c chosen s
  have cl := clauses (l.points s) (l.trans s) (l.rot s) (l.der s) B
  obtain ⟨e, he, hω⟩ := ChargeWitness.exists_limitA words s B
  have r := rep_of_limit words s B strictMono_id he hω
  set ω := ChargeWitness.functional (kernelOf (E.G s) (P.limit s) B.onto)
  have R := rules cl r
  -- words of labels
  have lab (w : Word Label) (hw : SepA (tests w)) :
      ω (w.map fun p => ((P.limit s).read (q p.1), p.2)) = ω (w.map fun p => ((P.limit s).read p.1, p.2)) := by
    obtain ⟨k, u, rfl⟩ : ∃ (k : ℕ) (u : Fin k → Label × Test), w = List.ofFn u := ⟨_, w.get, (List.ofFn_get w).symm⟩
    have su : Sp fun j => (u j).2 := (sepA_tests u).1 hw
    have h1 := hω (List.ofFn fun j => (q (u j).1, (u j).2)) ((sepA_tests _).2 su)
    have h2 := hω (List.ofFn u) hw
    have sq : SepA (tests ((List.ofFn u).map fun p => (q p.1, p.2))) := by simpa only [tests, List.map_map, Function.comp_def] using hw
    have t := (((C.words s _ hw).add (zero s _ hw)).add (zero s _ sq).neg).congr (G := fun i N =>
      corrA P.R (s.p i) (s.c N) ((List.ofFn u).map fun p => (q p.1, p.2)) - corrA P.R (s.p i) (s.c N) (List.ofFn u)) (fun i N => by ring) |>.sub strictMono_id he
    have h2' : List.ofFn u = List.ofFn fun j => ((u j).1, (u j).2) := rfl
    rw [h2'] at h2 t ⊢
    simp only [corrA_ofFn, List.map_ofFn, Function.comp_def] at h1 h2 t ⊢
    exact eq_of_tiny h1 h2 t
  have qonto : Surjective q := fun V => ⟨q (q (q V)), C.order V⟩
  have sep := fun (V : (P.limit s).T.L) ne => separating cl r V ne
  have ker (V : Label) (hV : (P.limit s).read V = 0) : (P.limit s).read (q V) = 0 := by
    by_contra ne
    obtain ⟨g, w, sw, nz⟩ := sep _ ne
    choose j hj using fun x => B.onto x
    choose i hi using qonto
    have sw' : SepA (g :: tests w) := sw
    have t := lab ((V, g) :: w.map fun p => (i (j p.1), p.2)) (by
      show SepA (g :: tests _)
      simpa only [tests, List.map_map, Function.comp_def] using sw')
    simp only [List.map_cons, List.map_map, Function.comp_def, hi, hj, hV] at t
    have idm : (w.map fun p => (p.1, p.2)) = w := by simp
    rw [idm] at t
    exact nz (t.trans (w_zero R (by simpa only [tests, List.map_map, Function.comp_def] using sw')))
  obtain ⟨ch, hc⟩ := FieldNodes.descend B.onto q ker
  have inv (w : Word (P.limit s).T.L) (hw : SepA (tests w)) : ω (w.map fun p => (ch p.1, p.2)) = ω w := by
    choose j hj using fun x => B.onto x
    have t := lab (w.map fun p => (j p.1, p.2)) (by simpa only [tests, List.map_map, Function.comp_def] using hw)
    simp only [List.map_map, Function.comp_def, hc, hj] at t
    simpa using t
  have o4 (V) : ch (ch (ch (ch V))) = V := by
    obtain ⟨V, rfl⟩ := B.onto V
    rw [← hc, ← hc, ← hc, ← hc, C.order]
  have conto : Surjective ch := fun V => ⟨ch (ch (ch V)), o4 V⟩
  have H := named s
  refine ⟨ch, ⟨LinearMap.ext fun V => ?_, fun w hw => ?_, fun k V hV => ?_, fun g V => ?_, ?_, fun α V => ?_⟩, hc⟩
  · simpa [pow_succ, Module.End.mul_apply] using o4 V
  · obtain ⟨k, u, rfl⟩ : ∃ (k : ℕ) (u : Fin k → (P.limit s).T.L × Test), w = List.ofFn u := ⟨_, w.get, (List.ofFn_get w).symm⟩
    choose j hj using fun x => B.onto x
    have c1 := B.continues k fun i => j (ch (u i).1)
    have c2 := B.continues k fun i => j (u i).1
    simp only [hj] at c1 c2
    rw [List.map_ofFn]
    refine vev_eq c1 c2 (fun x hx => ?_) (fun i => (u i).2) fun i => hw _ ((List.mem_ofFn' _ _).2 ⟨i, rfl⟩)
    have ix : Injective x := fun a b e => by
      by_contra n
      rcases lt_or_gt_of_ne n with l | l
      · exact (hx _ _ l).ne (by rw [e])
      · exact (hx _ _ l).ne (by rw [e])
    rw [B.value k _ x hx, B.value k _ x hx, ← kernel_read B ix, ← kernel_read B ix]
    simp only [hj]
    exact kernel_inv cl r inv (fun i => (u i).1) ix
  · rw [B.dim] at hV ⊢
    obtain ⟨V, hV, rfl⟩ := hV
    exact ⟨q V, C.dim k V hV, hc V⟩
  · obtain ⟨V, rfl⟩ := B.onto V
    rw [B.rot, ← hc, C.rot, ← hc, B.rot]
  · rw [← H.φ, ← hc, C.φ]
  · refine charge_var R sep ((ward s B.onto e0 id e ω strictMono_id he hω α).2) conto inv (fun μ => ?_) V
    rw [← H.Jb, ← hc, C.Jb]

/-- **The present leaf** from the charge on the lattice and the exactness without a charge. -/
theorem neutralExact (l : LatticeFacts P E) (c : ClosedLeaves) (chosen : Chosen P E) (words : SeparatedWords P E) (named : Named P n)
    (ward : EuclideanWard P) {X : Xi.Auxiliary P} (charge : LatticeCharge X E n) (zero : MassZero X) (exact : ScalarExact P) : NeutralExact P := by
  intro s e0 inj cu
  obtain ⟨q, C⟩ := charge
  obtain ⟨ch, S, -⟩ := exists_charge l c chosen words named ward zero C s e0
  refine ⟨ch, S, fun V ⟨hd, hr, hc⟩ hV => ?_⟩
  obtain ⟨a, Y, hY, hl, e⟩ := exact s e0 inj cu V hd hr hV
  refine ⟨(1 / 2 : ℂ) • (Y + I • ch Y), Submodule.smul_mem _ _ (add_mem hY (Submodule.smul_mem _ _ (S.dim _ _ hY))), ⟨fun A => ?_, fun z D hD => ?_⟩, ?_⟩
  · rw [map_smul, map_add, map_smul, ← S.rot, hl.1]
  · rw [map_smul, map_add, map_smul, ← S.rot, hl.2 z D hD]
    simp only [map_smul, smul_add, smul_smul]; congr 1 <;> ring_nf
  · have e' := congrArg ch e
    rw [hc, map_add, map_smul, S.φ, S.δb] at e'
    have : (2 : ℂ) • V = (P.limit s).T.δb 0 (Y + I • ch Y) := by
      rw [two_smul]; nth_rw 1 [e]; rw [e', map_add, map_smul]; module
    rw [map_smul, ← this, smul_smul]; norm_num

end LatticeDag.RingSplit
