import LatticeDag.Charges
import LatticeDag.Compact
import LatticeDag.FieldNodes
import LatticeDag.Ring
import LatticeDag.Variation
import LatticeDag.XiKernel
import Map.VacuumNonzero
import CurrentOdd

/-!
# The Euclidean symmetries of the A limit

`EuclideanSymmetry` from the Euclidean clauses of `FieldNodes`, the leaves about charges, and two leaves of this file.
The reconstructed theory `Built` has labels modulo null fields. `kernelOf` are the correlation functions at points, for these
labels. They have the properties `Clauses` of `XiKernel.lean`, so the local rules, the rotations and the separation of labels
are proved. The charge modulo four is a symmetry of the vacuum expectation values by `Ring.NeutralExact`; here it is carried to
the Euclidean points.
-/

noncomputable section

open scoped Topology SchwartzMap InnerProductSpace
open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeGap.Xi Function

namespace LatticeDag.Xi

open LatticeDag.FieldNodes

/-! ## Correlation functions for the labels of the limit -/

section kernelOf
variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}

/-- A linear choice of a lattice label for each label of the limit. -/
def sec (M : Mixture) (h : Surjective M.read) : M.T.L →ₗ[ℂ] Label :=
  (LinearMap.exists_rightInverse_of_surjective M.read (LinearMap.range_eq_top.2 h)).choose

theorem read_sec (h : Surjective M.read) (V : M.T.L) : M.read (sec M h V) = V :=
  LinearMap.congr_fun (LinearMap.exists_rightInverse_of_surjective M.read (LinearMap.range_eq_top.2 h)).choose_spec V

def kernelOf (G : Points) (M : Mixture) (h : Surjective M.read) : Ker M.T.L :=
  fun k x => (G k x).compLinearMap fun _ => sec M h

/-- At different points the functions depend on labels modulo null labels. -/
theorem congr_null {k : ℕ} {x : Fin k → E4} (hx : Injective x) (V V' : Fin k → Label) (h : ∀ j, V j - V' j ∈ null G) :
    G k x V = G k x V' := by
  classical
  have key : ∀ s : Finset (Fin k), G k x (s.piecewise V V') = G k x V' := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [← ih, Finset.piecewise_insert]
      have e : s.piecewise V V' = update (s.piecewise V V') a (V' a) := by
        rw [eq_comm, update_eq_self_iff, Finset.piecewise_eq_of_not_mem _ _ _ ha]
      have z := h a k a (s.piecewise V V') x hx
      rw [MultilinearMap.map_update_sub, ← e, sub_eq_zero] at z
      exact z
  simpa using key Finset.univ

theorem null_iff (B : Built S G o M) (V W : Label) : V - W ∈ null G ↔ M.read V = M.read W := by
  rw [← B.ker, LinearMap.mem_ker, map_sub, sub_eq_zero]

theorem kernel_read (B : Built S G o M) {k : ℕ} {x : Fin k → E4} (hx : Injective x) (V : Fin k → Label) :
    kernelOf G M B.onto k x (fun j => M.read (V j)) = G k x V :=
  congr_null hx _ _ fun _ => (null_iff B _ _).2 (read_sec _ _)

theorem par_read (B : Built S G o M) (V : Label) : M.T.par (M.read V) = M.read (o.par V) := B.rot _ V

theorem opar_opar (V : Label) : o.par (o.par V) = V := by
  rw [Ops.par, ← Module.End.mul_apply, ← map_mul]
  have : ((-1, -1) : SL2 × SL2) * (-1, -1) = 1 := by ext <;> simp
  rw [this]; simp

theorem lift_even (B : Built S G o M) (V : M.T.L) (h : M.T.par V = V) : ∃ V', M.read V' = V ∧ o.par V' = V' := by
  refine ⟨(1 / 2 : ℂ) • (sec M B.onto V + o.par (sec M B.onto V)), ?_, ?_⟩
  · rw [map_smul, map_add, ← par_read B, read_sec, h, ← two_smul ℂ V, smul_smul]; norm_num
  · rw [map_smul, map_add, opar_opar, add_comm]

theorem lift_odd (B : Built S G o M) (V : M.T.L) (h : M.T.par V = -V) : ∃ V', M.read V' = V ∧ o.par V' = -V' := by
  refine ⟨(1 / 2 : ℂ) • (sec M B.onto V - o.par (sec M B.onto V)), ?_, ?_⟩
  · rw [map_smul, map_sub, ← par_read B, read_sec, h, sub_neg_eq_add, ← two_smul ℂ V, smul_smul]; norm_num
  · rw [map_smul, map_sub, opar_opar, ← smul_neg, neg_sub]

theorem clauses (p : PointClauses S G o) (t : TranslationClause G) (r : RotationClauses G o)
    (d : DerivativeClause G o) (B : Built S G o M) : Clauses M.T (kernelOf G M B.onto) where
  empty x V := by
    have e : TimeOrdered (Fin.elim0 : Fin 0 → Test) := ⟨fun j => j.elim0, fun j => j.elim0⟩
    have h1 := p.kernel 0 (fun j => sec M B.onto (V j)) _ e
    rw [p.empty] at h1
    have h2 : ∀ y : Fin 0 → E4, G 0 y (fun j => sec M B.onto (V j)) * ∏ j, (Fin.elim0 : Fin 0 → Test) j (y j) =
        G 0 x fun j => sec M B.onto (V j) := fun y => by
      rw [Subsingleton.elim y x]; simp
    have one : (Measure.pi fun _ : Fin 0 => (volume : Measure E4)) Set.univ = 1 := by simp [Measure.pi_of_empty]
    simp only [h2, integral_const, volume_pi] at h1
    rw [measureReal_def, one, ENNReal.toReal_one, one_smul] at h1
    exact h1.symm
  smooth k V := p.smooth k _
  even k i j e V x hx h := by
    choose V' hV' using fun a => B.onto (V a)
    obtain ⟨W, hW, hp⟩ := lift_even B (V i) h
    set U := update V' i W
    have hU : (fun a => M.read (U a)) = V := by
      funext a
      by_cases ha : a = i
      · subst ha; simp [U, hW]
      · simp [U, ha, hV']
    have hs : (V ∘ Equiv.swap i j) = fun a => M.read ((U ∘ Equiv.swap i j) a) := by rw [← hU]; rfl
    rw [hs, kernel_read B (hx.comp (Equiv.injective _)), ← hU, kernel_read B hx]
    exact p.even k i j e U x hx (by simp [U, hp])
  odd k i j e V x hx h h' := by
    choose V' hV' using fun a => B.onto (V a)
    obtain ⟨W, hW, hp⟩ := lift_odd B (V i) h
    obtain ⟨W', hW', hp'⟩ := lift_odd B (V j) h'
    have ne : i ≠ j := fun q => by rw [q] at e; omega
    set U := update (update V' i W) j W'
    have hU : (fun a => M.read (U a)) = V := by
      funext a
      by_cases hb : a = j
      · subst hb; simp [U, hW']
      by_cases ha : a = i
      · subst ha; simp [U, hW, ne]
      · simp [U, ha, hb, hV']
    have hs : (V ∘ Equiv.swap i j) = fun a => M.read ((U ∘ Equiv.swap i j) a) := by rw [← hU]; rfl
    rw [hs, kernel_read B (hx.comp (Equiv.injective _)), ← hU, kernel_read B hx]
    exact p.odd k i j e U x hx (by simp [U, hp, ne]) (by simp [U, hp'])
  trans k y x V hx := t k y x _ hx
  rot k A C hA hC x x' hx he V := by
    have hx' : Injective x' := by
      intro a b q
      apply hx
      have h1 := he a
      rw [q, he b] at h1
      have uA : star A.1 * A.1 = 1 := (Matrix.mem_unitaryGroup_iff' (A := A.1)).1 hA
      have uC : C.1ᵀ * (star C.1)ᵀ = 1 := by
        rw [← Matrix.transpose_mul, (Matrix.mem_unitaryGroup_iff' (A := C.1)).1 hC, Matrix.transpose_one]
      have h2 := congrArg (fun m => star A.1 * m * (star C.1)ᵀ) h1
      simp only [Matrix.mul_assoc, uC, Matrix.mul_one] at h2
      simp only [← Matrix.mul_assoc, uA, Matrix.one_mul] at h2
      exact (euc_inj h2).symm
    refine Eq.trans ?_ (r.covariant k A C hA hC x x' hx he fun j => sec M B.onto (V j))
    refine congr_null hx' _ _ fun j => (null_iff B _ _).2 ?_
    rw [read_sec, ← B.rot, read_sec]
  der k j V x μ hx := by
    have h1 := d k j (fun a => sec M B.onto (V a)) x μ hx
    have h2 : G k x (update (fun a => sec M B.onto (V a)) j (o.der μ (sec M B.onto (V j)))) =
        kernelOf G M B.onto k x (update V j (M.T.der μ (V j))) := by
      refine congr_null hx _ _ fun a => (null_iff B _ _).2 ?_
      by_cases ha : a = j
      · subst ha; simp [read_sec, ← B.der]
      · simp [ha]
    rw [h2] at h1
    exact h1
  sep V ne := by
    have h1 : sec M B.onto V ∉ null G := fun h => ne (by
      rw [← B.ker, LinearMap.mem_ker, read_sec] at h; exact h)
    refine not_not.1 fun q => h1 fun k i V' x hx => ?_
    have h2 : kernelOf G M B.onto k x (update (fun a => M.read (V' a)) i V) = 0 :=
      not_not.1 fun q' => q ⟨k, i, _, x, hx, q'⟩
    rw [← h2]
    refine congr_null hx _ _ fun a => (null_iff B _ _).2 ?_
    by_cases ha : a = i
    · subst ha; simp
    · simp [ha, read_sec]

/-- A symmetry of the vacuum expectation values that commutes with the parity is a symmetry of the Euclidean functions. -/
theorem symmetric (cl : ∀ h, Clauses M.T (kernelOf G M h)) (B : Built S G o M)
    (ch : Module.End ℂ M.T.L) (par : ∀ V, ch (M.T.par V) = M.T.par (ch V))
    (inv : ∀ l : List (M.T.L × Test), (∀ q ∈ l, HasCompactSupport q.2) → vev M.T (l.map fun q => (ch q.1, q.2)) = vev M.T l)
    {k : ℕ} {x : Fin k → E4} (hx : Injective x) (V : Fin k → M.T.L) :
    kernelOf G M B.onto k x (fun j => ch (V j)) = kernelOf G M B.onto k x V := by
  set K := kernelOf G M B.onto
  have ordered (k) (V : Fin k → M.T.L) (x : Fin k → E4) (hx : ∀ i j, i < j → x i 0 < x j 0) :
      K k x (fun j => ch (V j)) = K k x V := by
    have inj : Injective x := fun a b e => by
      by_contra n
      rcases lt_or_gt_of_ne n with l | l
      · exact (hx _ _ l).ne (by rw [e])
      · exact (hx _ _ l).ne (by rw [e])
    choose U hU using fun j => B.onto (V j)
    choose U' hU' using fun j => B.onto (ch (V j))
    have e1 : K k x V = M.W k U (euclid x) := by
      rw [B.value k U x hx, ← kernel_read B inj]; simp only [hU]; rfl
    have e2 : K k x (fun j => ch (V j)) = M.W k U' (euclid x) := by
      rw [B.value k U' x hx, ← kernel_read B inj]; simp only [hU']; rfl
    rw [e1, e2]
    have c1 := B.continues k U
    have c2 := B.continues k U'
    simp only [hU] at c1
    simp only [hU'] at c2
    refine continues_unique_euclid (V := V) ⟨c2.1, fun h hh => ?_⟩ c1 hx
    have := inv (List.ofFn fun j => (V j, h j)) (by
      intro q hq
      obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hq
      exact hh j)
    simp only [vev, List.map_ofFn, Function.comp_def] at this
    rw [← this]
    exact c2.2 h hh
  have cM := cl B.onto
  let D : Points := fun k y => match k with
    | 0 => MultilinearMap.constOfIsEmpty ℂ (fun _ => Label) 1
    | k + 1 => ((K (k + 1) y).compLinearMap (fun _ => ch) - K (k + 1) y).compLinearMap fun _ => M.read
  have D0 (y V) : D 0 y V = 1 := rfl
  have D1 (k y) (V : Fin (k + 1) → Label) : D (k + 1) y V =
      K (k + 1) y (fun j => ch (M.read (V j))) - K (k + 1) y fun j => M.read (V j) := rfl
  have parR (V : Label) (e : o.par V = V) : M.T.par (M.read V) = M.read V := by rw [par_read B, e]
  have parR' (V : Label) (e : o.par V = -V) : M.T.par (M.read V) = -M.read V := by rw [par_read B, e, map_neg]
  have pc : PointClauses (fun k V f => ∫ y : Fin k → E4, D k y V * ∏ j, f j (y j)) D o := by
    refine ⟨fun V f => ?_, fun k V => ?_, fun k V f _ => rfl, fun k i j e V y hy h => ?_, fun k i j e V y hy h h' => ?_⟩
    · simp [D0, integral_const, measureReal_def, volume_pi, Measure.pi_of_empty]
    · cases k with
      | zero => exact contDiffOn_const
      | succ k => exact (cM.smooth _ _).sub (cM.smooth _ _)
    · cases k with
      | zero => exact i.elim0
      | succ k =>
        rw [D1, D1]
        have h1 := cM.even _ i j e (fun a => ch (M.read (V a))) y hy (by rw [← par, parR _ h])
        have h2 := cM.even _ i j e (fun a => M.read (V a)) y hy (parR _ h)
        exact congrArg₂ (· - ·) h1 h2
    · cases k with
      | zero => exact i.elim0
      | succ k =>
        rw [D1, D1, neg_sub']
        have h1 := cM.odd _ i j e (fun a => ch (M.read (V a))) y hy (by rw [← par, parR' _ h, map_neg])
          (by rw [← par, parR' _ h', map_neg])
        have h2 := cM.odd _ i j e (fun a => M.read (V a)) y hy (parR' _ h) (parR' _ h')
        exact congrArg₂ (· - ·) h1 h2
  have top := null_of_ordered pc ⊤ (fun _ _ => trivial) fun k i V y _ hy => by
    cases k with
    | zero => exact i.elim0
    | succ k => rw [D1, ordered _ _ y hy, sub_self]
  cases k with
  | zero => exact congrArg _ (Subsingleton.elim _ _)
  | succ k =>
    have z := top (x := sec M B.onto (V 0)) trivial (k + 1) 0 (fun j => sec M B.onto (V j)) x hx
    rw [update_eq_self (0 : Fin (k + 1)) (fun j => sec M B.onto (V j)), D1, sub_eq_zero] at z
    simpa only [read_sec] using z

end kernelOf

/-! ## Limits -/

/-- Small for all large periods and then all large cutoffs. Unlike `IterLim F 0` it does not ask that `F i N` converges at a fixed
period. -/
def Tiny (F : ℕ → ℕ → ℂ) : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ᶠ N in atTop, ‖F i N‖ < ε

theorem iterLim_const (c : ℂ) : IterLim (fun _ _ => c) c :=
  ⟨fun _ => c, Eventually.of_forall fun _ => tendsto_const_nhds, tendsto_const_nhds⟩

theorem tiny_of_iterLim {F : ℕ → ℕ → ℂ} {c : ℂ} (h : IterLim F c) : Tiny fun i N => F i N - c := by
  obtain ⟨b, h1, h2⟩ := h
  intro ε ε0
  filter_upwards [h1, Metric.tendsto_nhds.1 h2 (ε / 2) (half_pos ε0)] with i a b'
  filter_upwards [Metric.tendsto_nhds.1 a (ε / 2) (half_pos ε0)] with N a'
  rw [dist_eq_norm] at a' b'
  calc ‖F i N - c‖ = ‖(F i N - b i) + (b i - c)‖ := by rw [sub_add_sub_cancel]
    _ ≤ _ := norm_add_le _ _
    _ < ε := by linarith

theorem Tiny.add {F G : ℕ → ℕ → ℂ} (h : Tiny F) (h' : Tiny G) : Tiny fun i N => F i N + G i N := by
  intro ε ε0
  filter_upwards [h _ (half_pos ε0), h' _ (half_pos ε0)] with i a b
  filter_upwards [a, b] with N a b
  exact (norm_add_le _ _).trans_lt (by linarith)

theorem Tiny.sub {F : ℕ → ℕ → ℂ} (h : Tiny F) {q e : ℕ → ℕ} (hq : StrictMono q) (he : StrictMono e) :
    Tiny fun i N => F (q i) (e N) := fun ε ε0 =>
  (hq.tendsto_atTop.eventually (h ε ε0)).mono fun _ hi => he.tendsto_atTop.eventually hi

/-- If a small function converges, its limit is zero. -/
theorem iterLim_of_tiny {F : ℕ → ℕ → ℂ} (h : Tiny F) {c : ℂ} (hc : IterLim F c) : IterLim F 0 := by
  have : c = 0 := by
    by_contra n
    have e := (h (‖c‖ / 2) (by positivity)).and (tiny_of_iterLim hc (‖c‖ / 2) (by positivity))
    obtain ⟨i, a, b⟩ := e.exists
    obtain ⟨N, a, b⟩ := (a.and b).exists
    have := norm_sub_le (F i N) (F i N - c)
    rw [sub_sub_cancel] at this
    linarith
  exact this ▸ hc

theorem diff {F G : ℕ → ℕ → ℂ} {c c' : ℂ} (h : IterLim F c) (h' : IterLim G c') : IterLim (fun i N => F i N - G i N) (c - c') := by
  obtain ⟨b, h1, h2⟩ := h
  obtain ⟨b', h3, h4⟩ := h'
  exact ⟨fun i => b i - b' i, (h1.and h3).mono fun i h => h.1.sub h.2, h2.sub h4⟩

theorem eq_of_tiny {F G : ℕ → ℕ → ℂ} {c c' : ℂ} (h : IterLim F c) (h' : IterLim G c') (d : Tiny fun i N => F i N - G i N) :
    c = c' :=
  sub_eq_zero.1 ((diff h h').unique (iterLim_of_tiny d (diff h h')))

/-! ## Leaves -/

/-- **Leaf.** The lattice words with separated supports come close to the integrals of the point functions, also if they are not
ordered in time. `Selection` gives this for time-ordered words only. The statement says `Tiny`: at a fixed period a word that is not
ordered in time need not converge along the given cutoffs. The note turns points at equal times into points at
different times by a rotation, so it assumes zero vacuum energy. As for `FieldNodes.Rotations`, use `Energy.Choice P.tr` and `Energy.BoxFlux P` for this, not the node
`VacuumEnergyZero`, which is proved with this leaf.
Source: OA Schedule operators, Lemma 2 (b) (24), (25); OA Schedule limits, Theorem in §1. Owner: nobody. Closest merged:
`actualNativeRow_locality`; locality of one operator limit, without point functions. -/
def SeparatedWords (P : Programme) (E : Euclid P) : Prop :=
  ∀ (s : Selection P.R) (k : ℕ) (V : Fin k → Label) (f : Fin k → Test), Sp f →
    Tiny fun i N => P.R.corr (s.p i) (s.c N) V f - ∫ x : Fin k → E4, E.G s k x V * ∏ j, f j (x j)

/-- The flux of `J` around one field is the variation of the field, in every separated word. -/
def Ward (T : Theory) (ω : Word T.L → ℂ) (J : Fin 4 → T.L) (δ : Module.End ℂ T.L) : Prop :=
  ∀ (V : T.L) (g F : Test) (l : Word T.L), SepA (tests ((V, g) :: l)) → HasCompactSupport F →
    (∃ O, IsOpen O ∧ tsupport g ⊆ O ∧ ∀ x ∈ O, F x = 1) →
    (∀ f ∈ tests l, Disjoint (tsupport F) (tsupport f)) →
    ∑ μ, ω ((J μ, partialT μ F) :: (V, g) :: l) = ω ((δ V, g) :: l)

/-- **Leaf.** The flux of each supercurrent around one field is the variation of the field. That the total variation of a
separated word is zero is not part of the leaf; `total_of_chargeAction` proves it. Zero vacuum energy is needed: with energy density
`e ≠ 0` the flux of `J̄` around `J` alone is a multiple of `e`, and the centered variation has mean zero.
Source: OA Schedule symmetry, Lemma 1 (a), Theorem 1 (2). Owner: upstream, #1665 (measured Ward words) and #1718
(ordered local charge products) for parts at a cutoff. Closest merged: `originalU11RawFluxFromActual851`, a construction in one Hilbert
space without lattice, cutoff function or current. -/
def EuclideanWard (P : Programme) : Prop :=
  ∀ s : Selection P.R, EnergyZero (P.limit s).T → ∀ (q e : ℕ → ℕ) (ω : Word (P.limit s).T.L → ℂ), StrictMono q →
    StrictMono e → IsLimitA s q e ω → ∀ α,
      Ward (P.limit s).T ω (fun μ => (P.limit s).T.J μ α) ((P.limit s).T.δ α) ∧
      Ward (P.limit s).T ω (fun μ => (P.limit s).T.Jb μ α) ((P.limit s).T.δb α)

/-! ## The node -/

variable {P : Programme} {E : Euclid P}

theorem corrA_ofFn {tr : Trajectory} (R : Renormalization tr) (i N : ℕ) {k : ℕ} (V : Fin k → Label) (f : Fin k → Test) :
    corrA R i N (List.ofFn fun j => (V j, f j)) = R.corr i N V f := by
  simp only [corrA, Renormalization.corr, List.map_ofFn, Function.comp_def]

/-- Every limit of the words of A has the kernel of the limit theory. -/
theorem rep_of_limit (sw : SeparatedWords P E) (s : Selection P.R) (B : Built s.S (E.G s) (E.o s) (P.limit s))
    {q e : ℕ → ℕ} (hq : StrictMono q) (he : StrictMono e) {ω : Word (P.limit s).T.L → ℂ} (h : IsLimitA s q e ω) :
    Rep (kernelOf (E.G s) (P.limit s) B.onto) ω := by
  intro k w hw
  set V := fun j => sec (P.limit s) B.onto (w j).1
  have h1 := h (List.ofFn fun j => (V j, (w j).2)) ((sepA_tests _).2 hw)
  have h2 := (sw s k V _ hw).sub hq he
  simp only [corrA_ofFn, List.map_ofFn, Function.comp_def, V, read_sec] at h1
  exact eq_of_tiny h1 (iterLim_const _) h2

theorem expect_const {n : ℕ} [NeZero n] {β m : ℝ} (h : XuGap.ActualFiniteSU2OverlapU01.denominator (n := n) β m ≠ 0) (c : ℂ) :
    LatticeGap.expect (n := n) β m (fun _ => algebraMap ℂ _ c) = c := by
  let one : XuGap.ActualFiniteSU2OverlapU01.Config n → Obs n := fun _ => 1
  have e : (fun _ : XuGap.ActualFiniteSU2OverlapU01.Config n => algebraMap ℂ (Obs n) c) = c • one := by
    funext U; exact Algebra.algebraMap_eq_smul_one c
  have o : LatticeGap.expect (n := n) β m one = 1 := by
    simp only [LatticeGap.expect, one, berezin_one]
    exact div_self h
  rw [e, Compact.expect_smul, o, mul_one]

/-- The mean value of a field is zero on each lattice. -/
theorem corrA_single (i N : ℕ) (V : Label) (f : Test) : corrA P.R i N [(V, f)] = 0 := by
  set μ := LatticeGap.expect (P.tr.β i N) (P.tr.m i N) (P.R.smear i N V f) with hμ
  have e : (fun U => (List.map (fun p : Label × Test => P.R.field i N p.1 p.2 U) [(V, f)]).prod) =
      P.R.smear i N V f + fun _ => algebraMap ℂ _ (-μ) := by
    funext U
    simp only [List.map_cons, List.map_nil, List.prod_singleton, Pi.add_apply, map_neg, ← sub_eq_add_neg]
    rfl
  rw [corrA, e, Compact.expect_add _ _ (Compact.good_smear _ i N V f) (Compact.good_const _),
    expect_const (LatticeMap.vacuumNonzero P i N), ← hμ, add_neg_cancel]

/-- The fields are centered. -/
theorem centered_of_limit {s : Selection P.R} (onto : Surjective (P.limit s).read) {q e : ℕ → ℕ}
    {ω : Word (P.limit s).T.L → ℂ} (h : IsLimitA s q e ω) (V : (P.limit s).T.L) (f : Test) (hf : HasCompactSupport f) :
    ω [(V, f)] = 0 := by
  obtain ⟨V, rfl⟩ := onto V
  have h1 := h [(V, f)] ⟨by simpa [tests] using hf, by simp [tests]⟩
  refine h1.unique ?_
  simp only [corrA_single]
  exact ⟨fun _ => 0, Eventually.of_forall fun _ => tendsto_const_nhds, tendsto_const_nhds⟩

/-- The total variation of a separated word is zero in every limit of the words of A. -/
theorem total_of_chargeAction {P : Programme} {E : Euclid P}
    (l : LatticeFacts P E) (c : ClosedLeaves) (chosen : Chosen P E)
    (words : SeparatedWords P E) (sp : Charges.ChargeSpin P) (ca : Charges.ChargeAction P)
    (s : Selection P.R) (e0 : EnergyZero (P.limit s).T)
    {q e : ℕ → ℕ} (hq : StrictMono q) (he : StrictMono e)
    {ω : Word (P.limit s).T.L → ℂ} (hω : IsLimitA s q e ω) (α : Fin 2) :
    (∀ w, SepA (tests w) → varied ((P.limit s).T.δ α) ω [] w = 0) ∧
    (∀ w, SepA (tests w) → varied ((P.limit s).T.δb α) ω [] w = 0) := by
  have B := built l c chosen s
  have cl := clauses (l.points s) (l.trans s) (l.rot s) (l.der s) B
  have r := rep_of_limit words s B hq he hω
  have ord_zero : ∀ (δ : Module.End ℂ (P.limit s).T.L),
      (∀ w, varied δ (vev (P.limit s).T) [] w = 0) →
      ∀ k (V : Fin k → (P.limit s).T.L) (x : Fin k → E4), (∀ i j, i < j → x i 0 < x j 0) →
        kerVaried (P.limit s).T (kernelOf (E.G s) (P.limit s) B.onto) δ k x V = 0 := by
    intro δ hvev k V x hx
    have inj : Injective x := fun a b e => by
      by_contra n
      rcases lt_or_gt_of_ne n with lt | lt
      · exact (hx _ _ lt).ne (by rw [e])
      · exact (hx _ _ lt).ne (by rw [e])
    choose U hU using fun a b => B.onto (varTuple (P.limit s).T δ V a b)
    have hK : ∀ a, kernelOf (E.G s) (P.limit s) B.onto k x (varTuple (P.limit s).T δ V a) =
        (P.limit s).W k (U a) (euclid x) := fun a => by
      rw [B.value k (U a) x hx, ← kernel_read B inj (U a)]
      congr 1; funext b; exact (hU a b).symm
    rw [kerVaried_apply]
    simp only [hK]
    let Wsum : (Fin k → Fin 4 → ℂ) → ℂ := fun z => ∑ a : Fin k, (P.limit s).W k (U a) z
    have hdiff : DifferentiableOn ℂ Wsum (tube k) :=
      DifferentiableOn.sum fun a _ => (B.continues k (U a)).1
    have hlim : ∀ h : Fin k → Test, (∀ j, HasCompactSupport (h j)) →
        Tendsto (fun ε : ℝ => ∫ y : Fin k → E4, Wsum (pt y (ε * I)) * ∏ j, h j (y j))
          (𝓝[>] 0) (𝓝 0) := by
      intro h hh
      have hint : ∀ (a : Fin k) {ε : ℝ}, 0 < ε →
          Integrable fun y : Fin k → E4 => (P.limit s).W k (U a) (pt y (ε * I)) * ∏ j, h j (y j) := by
        intro a ε hε
        refine Continuous.integrable_of_hasCompactSupport (Continuous.mul ?_ ?_) (HasCompactSupport.mul_left ?_)
        · exact (B.continues k (U a)).1.continuousOn.comp_continuous
            (pt_cont.comp (f := fun y : Fin k → E4 => (y, (ε * I : ℂ))) (by fun_prop))
            fun y => pt_mem y (by simpa [upper] using hε)
        · exact continuous_finset_prod _ fun j _ => (h j).continuous.comp (continuous_apply j)
        · refine HasCompactSupport.of_support_subset_isCompact
            (isCompact_univ_pi fun j => (hh j).isCompact) fun y hy j _ => subset_tsupport _ fun h' => hy ?_
          exact Finset.prod_eq_zero (Finset.mem_univ j) h'
      have hsum_tend : Tendsto (fun ε : ℝ => ∑ a : Fin k,
          ∫ y : Fin k → E4, (P.limit s).W k (U a) (pt y (ε * I)) * ∏ j, h j (y j))
          (𝓝[>] 0)
          (𝓝 (∑ a : Fin k, vev (P.limit s).T
            (List.ofFn fun b => (varTuple (P.limit s).T δ V a b, h b)))) := by
        refine tendsto_finset_sum _ fun a _ => ?_
        have ca := (B.continues k (U a)).2 h hh
        simp only [hU a] at ca
        convert ca using 2 with ε
        · congr 1; funext y; congr 2; funext j μ
          by_cases hμ : μ = 0 <;> simp [pt, hμ] <;> ring
        · simp [vev, List.map_ofFn, Function.comp_def]
      have hz : (∑ a : Fin k, vev (P.limit s).T
          (List.ofFn fun b => (varTuple (P.limit s).T δ V a b, h b))) = 0 := by
        have := hvev (List.ofFn fun b => (V b, h b))
        rw [varied_ofFn] at this
        simpa only [List.nil_append] using this
      rw [hz] at hsum_tend
      refine hsum_tend.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [← integral_finset_sum _ fun a _ => hint a hε]
      exact integral_congr_ae (Eventually.of_forall fun y => by simp [Wsum, Finset.sum_mul])
    exact tube_unique hdiff hlim (euclid_mem hx)
  exact ⟨total_of_ordered cl r (Charges.par_δ (sp s e0) α) (ord_zero _ (vev_varied_Q (ca s e0) α)),
         total_of_ordered cl r (Charges.par_δb (sp s e0) α) (ord_zero _ (vev_varied_Qb (ca s e0) α))⟩

/-- **Node `EuclideanSymmetry`.** The premises after `ward` are leaves or nodes of other files. -/
theorem euclideanSymmetry_of_leaves (l : LatticeFacts P E) (c : ClosedLeaves) (chosen : Chosen P E)
    (words : SeparatedWords P E) (ward : EuclideanWard P)
    (cc : Charges.CurrentConserved P) (su : P.Supercharges) (inj : Charges.MixtureInjective P) (mu : P.CurrentMultiplet)
    (cu : P.Curl) (exact : Ring.NeutralExact P) (spin : Charges.ChargeSpin P) (action : Charges.ChargeAction P) : EuclideanSymmetry P := by
  intro s e0
  have B := built l c chosen s
  have cl := clauses (l.points s) (l.trans s) (l.rot s) (l.der s) B
  obtain ⟨ch, hc, hx⟩ := exact s e0 (cu s e0)
  refine ⟨ch, fun q e ω hq he hω => ?_⟩
  have r := rep_of_limit words s B hq he hω
  have seed : LocalStress.Seed (P.limit s).T :=
    { field_injective := inj s e0
      field_der := B.fields.field_der
      field_lor := B.relativity.field_lor
      local_even := B.locality.local_even
      a_pos := (su s e0).1.a_pos
      charge_star := (su s e0).2.charge_star
      charge_mixed := (su s e0).2.charge_mixed
      charge_lor := (su s e0).2.charge_lor
      variation := (su s e0).2.variation
      φ_scalar := (mu s e0).φ_scalar
      R_vector := (mu s e0).R_vector
      δR := (mu s e0).δR
      δbR := (mu s e0).δbR
      δbJ := (mu s e0).δbJ
      δJb := (mu s e0).δJb }
  have w := ward s e0 q e ω hq he hω
  have t := total_of_chargeAction l c chosen words spin action s e0 hq he hω
  exact
    { rules := rules cl r
      flux := fun α => ⟨LocalStress.current_odd seed α, (cc s e0).1 α, (w α).1, (t α).1⟩
      fluxb := fun α => ⟨LocalStress.mirror_odd seed α, (cc s e0).2.1 α, (w α).2, (t α).2⟩
      rotate := rotate cl r
      four :=
        { order := hc.order
          invariant := fun l hl => by
            obtain ⟨k, w, rfl⟩ : ∃ (k : ℕ) (w : Fin k → _), l = List.ofFn w := ⟨_, l.get, (List.ofFn_get l).symm⟩
            have hw := (sepA_tests w).1 hl
            have h1 := r k (fun j => (ch (w j).1, (w j).2)) hw
            have h2 : List.map (fun p => (ch p.1, p.2)) (List.ofFn w) = List.ofFn fun j => (ch (w j).1, (w j).2) := by
              rw [List.map_ofFn]; rfl
            rw [h2, h1, r k w hw]
            refine integral_congr_ae (Eventually.of_forall fun x => ?_)
            by_cases hx : Injective x
            · exact congrArg (· * _) (symmetric (fun _ => cl) B ch (fun V => hc.rot _ V) hc.invariant hx fun j => (w j).1)
            · simp only [Function.comp_apply, prod_noninj hw hx, mul_zero]
          dim := hc.dim
          rot := hc.rot
          φ := hc.φ
          δb := hc.δb
          exact := fun V hV hr hn hz => by
            obtain ⟨Y, hY, -, h⟩ := hx V ⟨hV, hr, hn⟩ hz
            exact ⟨Y, hY, h⟩ }
      centered := centered_of_limit B.onto hω
      separating := separating cl r }

end LatticeDag.Xi
