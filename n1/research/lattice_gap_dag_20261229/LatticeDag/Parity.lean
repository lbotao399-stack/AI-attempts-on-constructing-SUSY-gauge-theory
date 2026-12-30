import LatticeDag.SameLimit

/-!
# Fermion parity of the limit is fermion parity of the labels

A trace formula. Under the integral `x y` and `y x'` are the same, where `x'` is `x` with the sign of its parity. On each lattice the parity is
`lpar`; in the limit theory it is `T.par`. So the first field of a word may go to the last place in two ways, and the fields of `lpar V` and of
`T.par (read V)` have the same words. No positivity is used.
-/

noncomputable section

open scoped BigOperators Topology
open Filter MeasureTheory LatticeGap LatticeGap.Xi LatticeDag.Symmetry LatticeDag.FieldNodes LatticeDag.Xi

namespace LatticeDag.OneMap

/-! ### On each lattice -/

section
variable {n : ℕ} [NeZero n]

theorem berezin_cyclic (U : XuGap.ActualFiniteSU2OverlapU01.Config n) (m : ℝ) (x y : Obs n) :
    berezin U m (x * y) = berezin U m (y * obsPar n x) := by
  induction Exchange.mem_mon x using Submodule.span_induction with
  | zero => simp
  | add a b _ _ h h' => simp only [add_mul, map_add, mul_add, h, h']
  | smul c a _ h => simp only [smul_mul_assoc, map_smul, mul_smul_comm, h]
  | mem x hx =>
    obtain ⟨u, rfl⟩ := hx
    induction Exchange.mem_mon y using Submodule.span_induction with
    | zero => simp
    | add a b _ _ h h' => simp only [add_mul, map_add, mul_add, h, h']
    | smul c a _ h => simp only [smul_mul_assoc, map_smul, mul_smul_comm, h]
    | mem y hy =>
      obtain ⟨v, rfl⟩ := hy
      rw [obsPar_mon, mul_smul_comm, map_smul, Exchange.berezin_eq]
      have e := Exchange.word_word u v (XuGap.ActualFiniteSU2OverlapU01.majoranaMatrix U m) 1 1
      rw [one_mul, mul_one, map_sub, map_smul, sub_eq_zero] at e
      rcases Nat.even_or_odd (v.length + u.length) with h | h
      · rw [e]
        congr 1
        rcases Nat.even_or_odd u.length with a | a
        · rw [a.neg_one_pow, (a.mul_right _).neg_one_pow]
        · rw [a.neg_one_pow, (a.mul (by have := Nat.even_add.1 h; rwa [← Nat.not_even_iff_odd, this, Nat.not_even_iff_odd])).neg_one_pow]
      · have o : Exchange.mon v * Exchange.mon u ∈ Exchange.Par n 1 := by
          rw [← Exchange.mon_append]
          exact Submodule.subset_span ⟨_, by rw [List.length_append]; exact (ZMod.eq_one_iff_odd).2 h, rfl⟩
        rw [e, Exchange.berezinOf_odd _ o, smul_zero, smul_zero]

theorem expect_cyclic (β m : ℝ) (A B : XuGap.ActualFiniteSU2OverlapU01.Config n → Obs n) :
    expect β m (fun U => A U * B U) = expect β m fun U => B U * obsPar n (A U) := by
  simp only [expect, fun U => berezin_cyclic U m (A U) (B U)]

end

/-- The first field may go to the last place, with the sign of its parity. -/
theorem corrA_cyclic {tr : Trajectory} {R : Renormalization tr} (h : ∀ V, fam R (lpar V) = fpar (fam R V)) (i N : ℕ) (V : Label) (f : GoT.Test)
    (l : Word Label) : corrA R i N ((V, f) :: l) = corrA R i N (l ++ [(lpar V, f)]) := by
  have e : ∀ U, R.field i N (lpar V) f U = obsPar _ (R.field i N V f U) := fun U => by
    change field tr i N (fam R (lpar V)) f U = obsPar _ (field tr i N (fam R V) f U)
    rw [h, field_par]
  simp only [corrA, List.map_cons, List.prod_cons, List.map_append, List.prod_append, List.map_nil, List.prod_nil, mul_one, e]
  exact expect_cyclic _ _ _ _

/-! ### In the limit theory -/

section limit
variable {T : GoT.Theory} {K : Ker T.L} {ω : Word T.L → ℂ}

theorem sepA_perm {L : Type} {l l' : Word L} (p : l.Perm l') (h : SepA (tests l)) : SepA (tests l') :=
  ⟨fun f hf => h.1 f ((p.map Prod.snd).mem_iff.2 hf), ((p.map Prod.snd).pairwise_iff fun h => h.symm).1 h.2⟩

/-- All labels of a word with the sign of their parity. -/
def parW (T : GoT.Theory) (l : Word T.L) : Word T.L := l.map fun p => (T.par p.1, p.2)

theorem tests_parW (l : Word T.L) : tests (parW T l) = tests l := by simp [tests, parW, Function.comp_def]

theorem split_label (r : Rules T SepA ω) (l₁ l₂ : Word T.L) (V : T.L) (f : GoT.Test) (hd : SepA (tests (l₁ ++ (V, f) :: l₂))) :
    ω (l₁ ++ (V, f) :: l₂) = ω (l₁ ++ ((1 / 2 : ℂ) • (V + T.par V), f) :: l₂) + ω (l₁ ++ ((1 / 2 : ℂ) • (V - T.par V), f) :: l₂) ∧
    ω (l₁ ++ (T.par V, f) :: l₂) = ω (l₁ ++ ((1 / 2 : ℂ) • (V + T.par V), f) :: l₂) - ω (l₁ ++ ((1 / 2 : ℂ) • (V - T.par V), f) :: l₂) := by
  have d : ∀ W, SepA (tests (l₁ ++ (W, f) :: l₂)) := fun W => by simpa [tests] using hd
  constructor
  · have := r.label l₁ l₂ ((1 / 2 : ℂ) • (V + T.par V)) ((1 / 2 : ℂ) • (V - T.par V)) 1 f (d _)
    rw [one_mul] at this
    rw [← this]; congr 4; module
  · have := r.label l₁ l₂ ((1 / 2 : ℂ) • (V - T.par V)) ((1 / 2 : ℂ) • (V + T.par V)) (-1) f (d _)
    rw [sub_eq_add_neg, add_comm, ← neg_one_mul, ← this]; congr 4; module

theorem par_plus (V : T.L) : T.par ((1 / 2 : ℂ) • (V + T.par V)) = (1 / 2 : ℂ) • (V + T.par V) := by
  rw [map_smul, map_add, Xi.par_par, add_comm]

theorem par_minus (V : T.L) : T.par ((1 / 2 : ℂ) • (V - T.par V)) = -((1 / 2 : ℂ) • (V - T.par V)) := by
  rw [map_smul, map_sub, Xi.par_par, ← smul_neg, neg_sub]

/-- An even field goes to the last place. -/
theorem even_last (r : Rules T SepA ω) {V : T.L} (f : GoT.Test) (hV : T.par V = V) : ∀ l pre : Word T.L, SepA (tests (pre ++ (V, f) :: l)) →
    ω (pre ++ (V, f) :: l) = ω (pre ++ l ++ [(V, f)])
  | [], pre, _ => by simp
  | (W, g) :: l, pre, hd => by
    rw [r.even pre l V W f g hd hV]
    have := even_last r f hV l (pre ++ [(W, g)]) (sepA_perm (by simpa using (List.Perm.swap _ _ _).append_left pre) hd)
    simpa using this

/-- An odd field goes to the last place. The fields that it passes get the sign of their parity. -/
theorem odd_last (r : Rules T SepA ω) {V : T.L} (f : GoT.Test) (hV : T.par V = -V) : ∀ l pre : Word T.L, SepA (tests (pre ++ (V, f) :: l)) →
    ω (pre ++ (V, f) :: l) = ω (pre ++ parW T l ++ [(V, f)])
  | [], pre, _ => by simp [parW]
  | (W, g) :: l, pre, hd => by
    have d : ∀ W', SepA (tests (pre ++ (W', g) :: (V, f) :: l)) := fun W' => by
      have := sepA_perm ((List.Perm.swap (W, g) (V, f) l).append_left pre) hd
      simpa [tests] using this
    have d' : SepA (tests ((pre ++ [(V, f)]) ++ (W, g) :: l)) := by simpa using hd
    have a := (split_label r (pre ++ [(V, f)]) l W g d').1
    simp only [List.append_assoc, List.singleton_append] at a
    have b := (split_label r pre ((V, f) :: l) W g (d W)).2
    have e := r.even pre l _ V g f (d _) (par_plus W)
    have o := r.odd pre l _ V g f (d _) (par_minus W) hV
    have step : ω (pre ++ (V, f) :: (W, g) :: l) = ω (pre ++ (T.par W, g) :: (V, f) :: l) := by rw [a, b, e, o, sub_neg_eq_add]
    have := odd_last r f hV l (pre ++ [(T.par W, g)]) (by simpa using d (T.par W))
    rw [step]
    simpa [parW] using this

theorem parW_inv (h : Clauses T K) (r : Rep K ω) (l : Word T.L) (hd : SepA (tests l)) : ω (parW T l) = ω l := by
  have e : parW T l = List.ofFn fun j => (T.par (l.get j).1, (l.get j).2) := by
    conv_lhs => rw [parW, ← List.ofFn_get l, List.map_ofFn]
    rfl
  have s : Sp fun j => (l.get j).2 := (sepA_tests l.get).1 (by rwa [List.ofFn_get])
  have e' : ω l = ω (List.ofFn fun j => l.get j) := by rw [List.ofFn_get]
  rw [e, e', r _ (fun j => (T.par (l.get j).1, (l.get j).2)) s, r _ _ s]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : Function.Injective x
  · exact congrArg (· * _) (par_inv h x hx _)
  · simp only [prod_noninj s hx, mul_zero]

/-- The first field may go to the last place, with the sign of its parity. -/
theorem cyclic (h : Clauses T K) (r : Rep K ω) (V : T.L) (f : GoT.Test) (l : Word T.L) (hd : SepA (tests ((V, f) :: l))) :
    ω ((V, f) :: l) = ω (l ++ [(T.par V, f)]) := by
  have R := rules h r
  have d : ∀ W, SepA (tests ((W, f) :: l)) := fun W => hd
  have d' : ∀ W, SepA (tests (l ++ [(W, f)])) := fun W => sepA_perm (List.perm_append_singleton _ _).symm (d W)
  have a := (split_label R [] l V f hd).1
  have b := (split_label R l [] V f (d' V)).2
  have e := even_last R f (par_plus V) l [] (d _)
  have o := odd_last R f (par_minus V) l [] (d _)
  have p : ω (parW T l ++ [((1 / 2 : ℂ) • (V - T.par V), f)]) = -ω (l ++ [((1 / 2 : ℂ) • (V - T.par V), f)]) := by
    set W := (1 / 2 : ℂ) • (V - T.par V) with hW
    have q : parW T (l ++ [(W, f)]) = parW T l ++ [((-2 : ℂ) • W + W, f)] := by
      simp only [parW, List.map_append, List.map_cons, List.map_nil]
      rw [show T.par W = (-2 : ℂ) • W + W by rw [hW, par_minus]; module]
    have z := R.label (parW T l) [] W W (-2) f (by
      have := d' W
      rw [← tests_parW, q] at this
      simpa [tests] using this)
    rw [← parW_inv h r (l ++ _) (d' _), q, z]; ring
  simp only [List.nil_append] at a e o
  rw [a, b, e, o, p]; exact (sub_eq_add_neg _ _).symm

/-- The words of the limit theory. -/
theorem rep_omegaOf (K : Ker T.L) : Rep K (omegaOf K) := by
  intro k w _
  have key : ∀ (l : Word T.L) (w : Fin k → T.L × GoT.Test), l = List.ofFn w →
      omegaOf K l = ∫ x : Fin k → GoT.E4, K k x (fun j => (w j).1) * ∏ j, (w j).2 (x j) := by
    intro l w hl
    have hk : l.length = k := by rw [hl, List.length_ofFn]
    subst hk
    obtain rfl : w = l.get := List.ofFn_injective (hl.symm.trans (List.ofFn_get l).symm)
    rfl
  exact key _ w rfl

end limit

/-- The lattice words come close to the words of the limit theory. -/
theorem tiny_words {P : Programme} {E : Euclid P} (words : SeparatedWords P E) (s : Selection P.R)
    (B : Built s.S (E.G s) (E.o s) (P.limit s)) {w : Word Label} (hw : SepA (tests w)) :
    Tiny fun i N => corrA P.R (s.p i) (s.c N) w - omegaOf (kernelOf (E.G s) (P.limit s) B.onto) (rd s w) := by
  have hs : Sp fun j => (w.get j).2 := (sepA_tests w.get).1 (by rwa [List.ofFn_get])
  have q : rd s w = List.ofFn fun j => ((P.limit s).read (w.get j).1, (w.get j).2) := by
    conv_lhs => rw [rd, ← List.ofFn_get w, List.map_ofFn]
    rfl
  have e : omegaOf (kernelOf (E.G s) (P.limit s) B.onto) (rd s w) =
      ∫ x : Fin w.length → GoT.E4, E.G s w.length x (fun j => (w.get j).1) * ∏ j, (w.get j).2 (x j) := by
    rw [q, rep_omegaOf _ _ (fun j => ((P.limit s).read (w.get j).1, (w.get j).2)) hs]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : Function.Injective x
    · exact congrArg (· * _) (kernel_read B hx fun j => (w.get j).1)
    · simp only [prod_noninj hs hx, mul_zero]
  have c : ∀ i N, corrA P.R i N w = P.R.corr i N (fun j => (w.get j).1) fun j => (w.get j).2 := fun i N => by
    rw [← corrA_ofFn]; congr 1; exact (List.ofFn_get w).symm
  simp only [c, e]
  exact words s _ _ _ hs

/-- **Fermion parity of the limit is fermion parity of the labels**, if the renormalization commutes with parity. -/
theorem parityOfLabels_of_covariant {P : Programme} {E : Euclid P} (l : LatticeFacts P E) (c : ClosedLeaves) (chosen : Chosen P E)
    (words : SeparatedWords P E) (h : Covariant P.R) : ParityOfLabels P := by
  intro s V
  have B := built l c chosen s
  have cl := clauses (l.points s) (l.trans s) (l.rot s) (l.der s) B
  have r := rep_omegaOf (kernelOf (E.G s) (P.limit s) B.onto)
  set ω := omegaOf (kernelOf (E.G s) (P.limit s) B.onto)
  have lim := fun w hw => tiny_words words s B (w := w) hw
  -- the two ways to the last place
  have key : ∀ f w, SepA (tests ((V, f) :: w)) → ω (rd s ((lpar V, f) :: w)) = ω (((P.limit s).T.par ((P.limit s).read V), f) :: rd s w) := by
    intro f w hw
    have d : SepA (tests ((lpar V, f) :: w)) := hw
    have a := lim _ d
    have b := lim (w ++ [(V, f)]) (sepA_perm (List.perm_append_singleton _ _).symm hw)
    simp only [corrA_cyclic h.par, lpar_lpar] at a
    have t : ω (rd s ((lpar V, f) :: w)) = ω (rd s (w ++ [(V, f)])) := by
      refine eq_of_tiny (iterLim_const _) (iterLim_const _) fun ε ε0 => ?_
      filter_upwards [a _ (half_pos ε0), b _ (half_pos ε0)] with i a b
      filter_upwards [a, b] with N a b
      rw [← sub_sub_sub_cancel_left _ _ (corrA P.R (s.p i) (s.c N) (w ++ [(V, f)]))]
      exact (norm_sub_le _ _).trans_lt (by linarith)
    rw [t, rd_append, cyclic cl r _ f _ (by rw [← tests_rd (s := s)] at hw; exact hw), Xi.par_par]
    rfl
  by_contra ne
  obtain ⟨f, w, hd, nz⟩ := separating cl r _ (sub_ne_zero.2 ne)
  obtain ⟨w, rfl⟩ := lift_word (s := s) B.onto w
  have e := (rules cl r).label [] (rd s w) ((P.limit s).T.par ((P.limit s).read V)) ((P.limit s).read (lpar V)) (-1) f hd
  have k := key f w (by rw [← tests_rd (s := s)]; exact hd)
  rw [rd_cons] at k
  refine nz ?_
  simp only [List.nil_append, k, neg_one_mul, neg_add_cancel, neg_one_smul] at e
  rw [← e, neg_add_eq_sub]

end LatticeDag.OneMap
