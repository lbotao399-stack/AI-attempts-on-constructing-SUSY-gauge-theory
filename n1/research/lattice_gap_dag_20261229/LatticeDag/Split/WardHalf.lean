import LatticeDag.Split.Reflect
import LatticeDag.Split.Ward

/-!
# Half of the leaf for the supercurrents

`WardBesideHalf` and `OuterDecayHalf` are `Ordered.WardBeside` and `Ordered.OuterDecay` for the currents `J` only. The halves for `J̄` follow (`wardBeside_of_half`, `outerDecay_of_half`):

* the words converge to the functions `E.G` (`SeparatedWordsO`), so both halves are statements about these functions;
* the functions have the reflection of the time axis at all different points (`Split.reflect_word`);
* the list of names is its own mirror (`MirrorList`): `J̄` is the reflection of `J`, and `δ̄` that of `δ`.

A reflected word has the reversed order. `cyclic` brings the last field to the front: the other fields get their parity. So no sign is left, and the number `c` becomes its conjugate.
OA is `n1/research/overlap_adjoint_20261205`.
-/

noncomputable section

open scoped Topology SchwartzMap ComplexConjugate
open MeasureTheory Filter Set GoT GoT.Theory LatticeGap LatticeGap.Xi Function
open LatticeDag.FieldNodes LatticeDag.BoundsSplit LatticeDag.Xi LatticeDag.Action LatticeDag.Split LatticeDag.Symmetry LatticeDag.NameList

namespace LatticeDag.Ordered

variable {P : Programme} {R' : Renormalization P.tr} {n : Names}

/-! ## The two leaves -/

/-- **Leaf, core.** The Ward identity of the supercurrents `J_α`, for every field beside every word. There is no premise on the vacuum energy. It is the first half of `WardBeside`.
[OA overlap_schedule_symmetry_dec26.md, Theorem 1, l.92-105: "Nothing is assumed on the vacuum energy. For each `w̄` there are unique linear maps `Q_α, Q̄_α̇ : 𝒬_w̄ → 𝒬_{w̄+1/2}` ... such that for all
`V ∈ 𝒱_w̄`, all `g` and all words `W` away from `supp g` ... `ω(q_α Ō(V;g) W) = ω(Ō(Q_α V;g) W) + c_α(V;g) ω(W)` ... and the mirror of the second line. The numbers `c` are the values of the left sides
for `W=1`."]
The mirror, the same for `J̄`, is a theorem (`wardBeside_of_half`). All remarks at `WardBeside` hold here too. -/
def WardBesideHalf (P : Programme) (R' : Renormalization P.tr) (n : Names) : Prop := ∀ α, FluxIsVariation P R' (fun μ => n.J μ α) (n.δ α)

/-- **Leaf, core.** At zero vacuum energy the numbers `c` of `WardBesideHalf` are zero. It is a statement about two fields, a current `J_α` and `V`. It is the first half of `OuterDecay`.
[OA overlap_schedule_symmetry_dec26.md, Theorem 2, l.109-114: "Let the vacuum energy `e` of the older functional on the same sequences be zero. (a) If `f=1` near all supports of a word `F`, then
`ω(q_α F) = ω(q̄_α̇ F) = ... = 0`. So the numbers `c` in (2) are zero"]
The same for `J̄` is a theorem (`outerDecay_of_half`). All remarks at `OuterDecay` hold here too. -/
def OuterDecayHalf (P : Programme) (R' : Renormalization P.tr) (n : Names) : Prop := ∀ α, SmallFlux P R' fun μ => n.J μ α

/-! ## Test functions -/

/-- The sign of the time direction. -/
theorem theta_partial (μ : Fin 4) (f : Test) : theta (partialT μ (theta f)) = -(sg μ) • partialT μ f := by
  have key (h : Test) : theta (partialT μ h) = -(sg μ) • partialT μ (theta h) := by
    ext x
    have hf : HasFDerivAt h (fderiv ℝ h (FieldNodes.flip x)) (flipE x) := h.differentiableAt.hasFDerivAt
    have h1 : HasFDerivAt (theta h) ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp ((fderiv ℝ h (FieldNodes.flip x)).comp (flipE : E4 →L[ℝ] E4))) x :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x (hf.comp x flipE.hasFDerivAt)
    rw [theta_apply, partial_apply, SchwartzMap.smul_apply, partial_apply, h1.fderiv]
    change _ = _ • conj (fderiv ℝ h (FieldNodes.flip x) (FieldNodes.flip _))
    by_cases e : μ = 0
    · subst e
      have : FieldNodes.flip (EuclideanSpace.single 0 (1 : ℝ)) = -EuclideanSpace.single 0 1 := by
        ext i; by_cases h : i = 0 <;> simp [FieldNodes.flip, e0, h]; norm_num
      rw [this]; simp [sg]
    · have : FieldNodes.flip (EuclideanSpace.single μ (1 : ℝ)) = EuclideanSpace.single μ 1 := by
        simp [FieldNodes.flip, Ne.symm e]
      rw [this]; simp [sg, e]
  rw [key, theta_theta]

theorem theta_disjoint {f g : Test} (h : Disjoint (tsupport f) (tsupport g)) : Disjoint (tsupport (theta f)) (tsupport (theta g)) :=
  Set.disjoint_left.2 fun _ hx hy => Set.disjoint_left.1 h (theta_supp hx) (theta_supp hy)

theorem sepA_mirror {T : Theory} {w : Word T.L} (h : SepA (tests w)) : SepA (tests (mirrorW w)) := by
  have e : tests (mirrorW w) = ((tests w).map theta).reverse := by simp [tests, mirrorW, List.map_reverse, Function.comp_def]
  rw [e]
  refine ⟨fun f hf => ?_, List.pairwise_reverse.2 (List.pairwise_map.2 (h.2.imp fun d => (theta_disjoint d).symm))⟩
  rw [List.mem_reverse, List.mem_map] at hf
  obtain ⟨g, hg, rfl⟩ := hf
  exact theta_compact (h.1 g hg)

theorem Plateau.theta {g F : Test} {l l' : List Test} (p : Plateau g F l) (h : SepA (theta g :: l')) (e : ∀ f ∈ l', ∃ f' ∈ l, f = FieldNodes.theta f') :
    Plateau (FieldNodes.theta g) (FieldNodes.theta F) l' := by
  obtain ⟨O, oO, sO, o⟩ := p.one
  refine ⟨h, theta_compact p.cpt, ⟨FieldNodes.flip ⁻¹' O, oO.preimage FieldNodes.flip_continuous, fun x hx => sO (theta_supp hx), fun x hx => ?_⟩, fun f hf => ?_⟩
  · rw [theta_apply, o _ hx, map_one]
  · obtain ⟨f', hf', rfl⟩ := e f hf
    exact theta_disjoint (p.away f' hf')

/-! ## The order of the fields in a limit theory -/

section
variable {T : Theory} {K : Ker T.L} {ω : Word T.L → ℂ}

/-- The parity of every field of a word. -/
def parW (w : Word T.L) : Word T.L := w.map fun p => (T.par p.1, p.2)

theorem parW_parW (w : Word T.L) : parW (parW w) = w := by simp [parW, Function.comp_def, Xi.par_par]
theorem tests_parW (w : Word T.L) : tests (parW w) = tests w := by simp [parW, tests, Function.comp_def]

theorem sepA_perm {l l' : List Test} (h : l.Perm l') (s : SepA l) : SepA l' :=
  ⟨fun f hf => s.1 f (h.mem_iff.2 hf), (h.pairwise_iff fun d => Disjoint.symm d).1 s.2⟩

theorem omega_parW (cl : Clauses T K) (r : Rep K ω) {w : Word T.L} (hw : SepA (tests w)) : ω (parW w) = ω w := by
  obtain ⟨k, u, rfl⟩ : ∃ (k : ℕ) (u : Fin k → T.L × Test), w = List.ofFn u := ⟨_, w.get, (List.ofFn_get w).symm⟩
  have hs := (sepA_tests u).1 hw
  have e : parW (List.ofFn u) = List.ofFn fun j => (T.par (u j).1, (u j).2) := by rw [parW, List.map_ofFn]; rfl
  rw [e, r k (fun j => (T.par (u j).1, (u j).2)) hs, r k u hs]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : Injective x
  · exact congrArg (· * _) (par_inv cl x hx fun j => (u j).1)
  · simp only [prod_noninj hs hx, mul_zero]

/-- A label is the sum of its even and its odd part. -/
theorem split_par (V : T.L) : ∃ a b, V = a + b ∧ T.par a = a ∧ T.par b = -b := by
  refine ⟨(1 / 2 : ℂ) • (V + T.par V), (1 / 2 : ℂ) • (V - T.par V), by module, ?_, ?_⟩
  · rw [map_smul, map_add, Xi.par_par, add_comm]
  · rw [map_smul, map_sub, Xi.par_par, ← smul_neg, neg_sub]

variable (rl : Rules T SepA ω)
include rl

theorem add_label (l₁ l₂ : Word T.L) (V W : T.L) (f : Test) (h : SepA (tests (l₁ ++ (V, f) :: l₂))) :
    ω (l₁ ++ (V + W, f) :: l₂) = ω (l₁ ++ (V, f) :: l₂) + ω (l₁ ++ (W, f) :: l₂) := by simpa using rl.label l₁ l₂ V W 1 f h

theorem smul_label (l₁ l₂ : Word T.L) (V : T.L) (c : ℂ) (f : Test) (h : SepA (tests (l₁ ++ (V, f) :: l₂))) :
    ω (l₁ ++ (c • V, f) :: l₂) = c * ω (l₁ ++ (V, f) :: l₂) := by
  have z := rl.label l₁ l₂ 0 0 1 f (by simpa [tests] using h)
  simp only [smul_zero, add_zero, one_mul, left_eq_add] at z
  simpa [z] using rl.label l₁ l₂ V 0 c f h

theorem smul_test (l₁ l₂ : Word T.L) (V : T.L) (c : ℂ) (f : Test) (h : SepA (tests (l₁ ++ (V, f) :: l₂))) :
    ω (l₁ ++ (V, c • f) :: l₂) = c * ω (l₁ ++ (V, f) :: l₂) := by
  have h0 : SepA (tests (l₁ ++ (V, (0 : Test)) :: l₂)) := by
    have e (f : Test) : tests (l₁ ++ (V, f) :: l₂) = tests l₁ ++ f :: tests l₂ := by simp [tests]
    rw [e] at h ⊢
    have t : tsupport ((0 : Test) : E4 → ℂ) = ∅ := by simp [tsupport_eq_empty_iff]
    simp only [SepA, List.pairwise_append, List.mem_append, List.mem_cons, List.pairwise_cons] at h ⊢
    refine ⟨fun g hg => ?_, h.2.1, ⟨fun g _ => by rw [t]; exact Set.empty_disjoint _, h.2.2.1.2⟩, fun a ha b hb => ?_⟩
    · rcases hg with hg | rfl | hg
      · exact h.1 g (.inl hg)
      · exact HasCompactSupport.zero
      · exact h.1 g (.inr (.inr hg))
    · rcases hb with rfl | hb
      · rw [t]; exact Set.disjoint_empty _
      · exact h.2.2.2 a ha b (.inr hb)
  have z := rl.test l₁ l₂ V 1 0 0 h0 h0
  simp only [smul_zero, add_zero, one_mul, left_eq_add] at z
  simpa [z] using rl.test l₁ l₂ V c f 0 h h0

/-- An odd field passes one field. -/
theorem pass_odd (l₁ l₂ : Word T.L) (V W : T.L) (f g : Test) (hW : T.par W = -W) (h : SepA (tests (l₁ ++ (V, f) :: (W, g) :: l₂))) :
    ω (l₁ ++ (V, f) :: (W, g) :: l₂) = ω (l₁ ++ (W, g) :: (T.par V, f) :: l₂) := by
  obtain ⟨a, b, rfl, ha, hb⟩ := split_par V
  have t (a : T.L) : SepA (tests (l₁ ++ (a, f) :: (W, g) :: l₂)) := by simpa [tests] using h
  have t' (a : T.L) : SepA (tests ((l₁ ++ [(W, g)]) ++ (a, f) :: l₂)) := by
    refine sepA_perm ?_ (t a)
    simp only [tests, List.map_append, List.map_cons, List.append_assoc, List.map_nil, List.singleton_append]
    exact (List.Perm.swap _ _ _).append_left _
  have q (c : T.L) : l₁ ++ (W, g) :: (c, f) :: l₂ = (l₁ ++ [(W, g)]) ++ (c, f) :: l₂ := by simp
  rw [add_label rl _ _ _ _ _ (t a), rl.even _ _ _ _ _ _ (t a) ha, rl.odd _ _ _ _ _ _ (t b) hb hW, map_add, ha, hb, ← neg_one_smul ℂ b, q, q, q,
    add_label rl _ _ _ _ _ (t' a), smul_label rl _ _ _ _ _ (t' b), neg_one_mul]

/-- An even field passes one field. -/
theorem pass_even (l₁ l₂ : Word T.L) (V W : T.L) (f g : Test) (hW : T.par W = W) (h : SepA (tests (l₁ ++ (V, f) :: (W, g) :: l₂))) :
    ω (l₁ ++ (V, f) :: (W, g) :: l₂) = ω (l₁ ++ (W, g) :: (V, f) :: l₂) := by
  refine (rl.even _ _ _ _ _ _ (sepA_perm ?_ h) hW).symm
  simp only [tests, List.map_append, List.map_cons]
  exact (List.Perm.swap _ _ _).append_left _

theorem front_odd (W : T.L) (g : Test) (hW : T.par W = -W) : ∀ u l₁ : Word T.L, SepA (tests (l₁ ++ (u ++ [(W, g)]))) → ω (l₁ ++ (u ++ [(W, g)])) = ω (l₁ ++ (W, g) :: parW u) := by
  intro u
  induction u with
  | nil => intro l₁ _; rfl
  | cons p u ih =>
    intro l₁ h
    have e : l₁ ++ ((p :: u) ++ [(W, g)]) = (l₁ ++ [p]) ++ (u ++ [(W, g)]) := by simp
    rw [e] at h ⊢
    rw [ih _ h]
    have e' : (l₁ ++ [p]) ++ (W, g) :: parW u = l₁ ++ (p.1, p.2) :: (W, g) :: parW u := by simp
    rw [e', pass_odd rl _ _ _ _ _ _ hW]; · rfl
    refine sepA_perm ?_ h
    rw [← e']
    simp only [tests, List.map_append, List.map_cons, List.map_nil]
    refine List.Perm.append_left _ ?_
    have : List.map Prod.snd (parW u) = List.map Prod.snd u := tests_parW u
    rw [this]; exact List.perm_append_singleton _ _

theorem front_even (W : T.L) (g : Test) (hW : T.par W = W) : ∀ u l₁ : Word T.L, SepA (tests (l₁ ++ (u ++ [(W, g)]))) → ω (l₁ ++ (u ++ [(W, g)])) = ω (l₁ ++ (W, g) :: u) := by
  intro u
  induction u with
  | nil => intro l₁ _; rfl
  | cons p u ih =>
    intro l₁ h
    have e : l₁ ++ ((p :: u) ++ [(W, g)]) = (l₁ ++ [p]) ++ (u ++ [(W, g)]) := by simp
    rw [e] at h ⊢
    rw [ih _ h]
    have e' : (l₁ ++ [p]) ++ (W, g) :: u = l₁ ++ (p.1, p.2) :: (W, g) :: u := by simp
    rw [e', pass_even rl _ _ _ _ _ _ hW]
    refine sepA_perm ?_ h
    rw [← e']
    simp only [tests, List.map_append, List.map_cons, List.map_nil]
    exact List.Perm.append_left _ (List.perm_append_singleton _ _)

omit rl in
/-- **The last field comes to the front**, and the other fields get their parity. -/
theorem cyclic (cl : Clauses T K) (r : Rep K ω) (u : Word T.L) (W : T.L) (g : Test) (h : SepA (tests (u ++ [(W, g)]))) : ω (u ++ [(W, g)]) = ω ((W, g) :: parW u) := by
  have rl := rules cl r
  obtain ⟨a, b, rfl, ha, hb⟩ := split_par W
  have t (c : T.L) : SepA (tests (u ++ [(c, g)])) := by simpa [tests] using h
  have t' (c : T.L) : SepA (tests ((c, g) :: parW u)) := by
    refine sepA_perm ?_ (t c)
    have : List.map Prod.snd (parW u) = List.map Prod.snd u := tests_parW u
    simp only [tests, List.map_append, List.map_cons, List.map_nil, this]
    exact List.perm_append_singleton _ _
  have s1 := add_label rl u [] a b g (t a)
  have s2 := add_label rl [] (parW u) a b g (t' a)
  have e1 := front_even rl a g ha u [] (t a)
  have e2 := front_odd rl b g hb u [] (t b)
  simp only [List.nil_append] at s2 e1 e2
  have e3 : ω ((a, g) :: u) = ω ((a, g) :: parW u) := by
    have := omega_parW cl r (w := (a, g) :: parW u) (t' a)
    rw [← this]
    simp only [parW, List.map_cons, ha]
    exact congrArg (fun v => ω ((a, g) :: v)) (parW_parW u).symm
  rw [s1, s2, e1, e2, e3]

/-! ## The reflected flux -/

omit rl in
theorem mirror_cons (p : T.L × Test) (w : Word T.L) : mirrorW (p :: w) = mirrorW w ++ [(T.star p.1, theta p.2)] := by simp [mirrorW]

omit rl in
theorem mirror_mirror (ss : ∀ V, T.star (T.star V) = V) (w : Word T.L) : mirrorW (mirrorW w) = w := by
  simp [mirrorW, List.map_reverse, Function.comp_def, ss, theta_theta]

/-- The word that is reflected into `w`, up to the order. -/
def back (w : Word T.L) : Word T.L := mirrorW (parW w)

omit rl in
theorem back_nil : back ([] : Word T.L) = [] := rfl

omit rl in
/-- One field before the word. -/
theorem reflect_front (cl : Clauses T K) (r : Rep K ω) (ss : ∀ V, T.star (T.star V) = V) (rf : ∀ w : Word T.L, SepA (tests w) → ω (mirrorW w) = conj (ω w))
    (X : T.L) (f : Test) (w : Word T.L) (h : SepA (tests ((X, theta f) :: back w))) : conj (ω ((X, theta f) :: back w)) = ω ((T.star X, f) :: w) := by
  have h' := sepA_mirror h
  rw [← rf _ h, mirror_cons, back, mirror_mirror ss, theta_theta]
  rw [mirror_cons, back, mirror_mirror ss, theta_theta] at h'
  rw [cyclic cl r _ _ _ h', parW_parW]

omit rl in
/-- A word alone. -/
theorem reflect_back (cl : Clauses T K) (r : Rep K ω) (ss : ∀ V, T.star (T.star V) = V) (rf : ∀ w : Word T.L, SepA (tests w) → ω (mirrorW w) = conj (ω w))
    (w : Word T.L) (h : SepA (tests w)) : conj (ω (back w)) = ω w := by
  have h1 : SepA (tests (parW w)) := by rwa [tests_parW]
  rw [back, ← rf _ (sepA_mirror h1), mirror_mirror ss, omega_parW cl r h]

omit rl in
/-- A current and one field before the word. The signs of the adjoint current and of the derivative cancel. -/
theorem reflect_current (cl : Clauses T K) (r : Rep K ω) (ss : ∀ V, T.star (T.star V) = V) (rf : ∀ w : Word T.L, SepA (tests w) → ω (mirrorW w) = conj (ω w))
    {j jb : T.L} {μ : Fin 4} (hj : T.star j = -(sg μ • jb)) (odd : T.par jb = -jb) (V : T.L) (g F : Test) (w : Word T.L)
    (h : SepA (tests ((j, partialT μ (theta F)) :: (T.star (T.par V), theta g) :: back w))) (h' : SepA (tests ((jb, partialT μ F) :: (V, g) :: w))) :
    conj (ω ((j, partialT μ (theta F)) :: (T.star (T.par V), theta g) :: back w)) = ω ((jb, partialT μ F) :: (V, g) :: w) := by
  have rl := rules cl r
  have h1 := sepA_mirror h
  have e : mirrorW ((j, partialT μ (theta F)) :: (T.star (T.par V), theta g) :: back w) =
      (parW w ++ [(T.par V, g)]) ++ [((-sg μ) • jb, (-sg μ) • partialT μ F)] := by
    rw [mirror_cons, mirror_cons, back, mirror_mirror ss, theta_theta, theta_partial, hj, ss, neg_smul (sg μ) jb]
  rw [← rf _ h, e]
  rw [e] at h1
  have e2 : parW (parW w ++ [(T.par V, g)]) = w ++ [(V, g)] := by
    have := parW_parW (w ++ [(V, g)]); simpa [parW] using this
  have h2 : SepA (tests (w ++ [(V, g)])) := by
    refine sepA_perm ?_ (RingSplit.sepA_cons.1 h').2.2
    simp only [tests, List.map_append, List.map_cons, List.map_nil]
    exact (List.perm_append_singleton _ _).symm
  have h3 : SepA (tests ((jb, partialT μ F) :: (w ++ [(V, g)]))) := by
    refine sepA_perm ?_ h'
    simp only [tests, List.map_append, List.map_cons, List.map_nil]
    exact ((List.perm_append_singleton _ _).symm).cons _
  have h4 : SepA (tests ((jb, (-sg μ) • partialT μ F) :: (w ++ [(V, g)]))) := by
    refine sepA_perm ?_ h1
    have : List.map Prod.snd (parW w) = List.map Prod.snd w := tests_parW w
    simp only [tests, List.map_append, List.map_cons, List.map_nil, this]
    exact List.perm_append_singleton _ _
  rw [cyclic cl r _ _ _ h1, e2]
  have a1 := smul_label rl [] (w ++ [(V, g)]) jb (-sg μ) ((-sg μ) • partialT μ F) h4
  have a2 := smul_test rl [] (w ++ [(V, g)]) jb (-sg μ) (partialT μ F) h3
  simp only [List.nil_append] at a1 a2
  have q : -sg μ * (-sg μ * ω ((jb, partialT μ F) :: (w ++ [(V, g)]))) = ω ((jb, partialT μ F) :: (w ++ [(V, g)])) := by
    rw [← mul_assoc, neg_mul_neg, sg_sq, one_mul]
  rw [a1, a2, q]
  -- the field comes to the front
  have c := cyclic cl r ((jb, partialT μ F) :: w) V g h3
  rw [List.cons_append] at c
  have h5 : SepA (tests ((V, g) :: (T.par jb, partialT μ F) :: parW w)) := by
    refine sepA_perm ?_ h'
    have : List.map Prod.snd (parW w) = List.map Prod.snd w := tests_parW w
    simp only [tests, List.map_cons, this]
    exact List.Perm.swap _ _ _
  have o := pass_odd rl [] (parW w) V (T.par jb) g (partialT μ F) (by rw [odd, map_neg, odd]) h5
  simp only [List.nil_append] at o
  have z : ω ((T.par jb, partialT μ F) :: (T.par V, g) :: parW w) = ω ((jb, partialT μ F) :: (V, g) :: w) := omega_parW cl r (w := (jb, partialT μ F) :: (V, g) :: w) h'
  exact c.trans (o.trans z)

end

/-! ## The halves for `J̄` -/

/-- What is used of one selection. -/
structure MirrorAt {E : Euclid P} (s : Selection P.R) (B : Built s.S (E.G s) (E.o s) (P.limit s)) (J Jb : Fin 4 → Label) (δ δb : Module.End ℂ Label) : Prop where
  cl : Clauses (P.limit s).T (kernelOf (E.G s) (P.limit s) B.onto)
  ss : ∀ V, (P.limit s).T.star ((P.limit s).T.star V) = V
  rf : ∀ w : Word (P.limit s).T.L, SepA (tests w) → omegaOf (kernelOf (E.G s) (P.limit s) B.onto) (mirrorW w) = conj (omegaOf (kernelOf (E.G s) (P.limit s) B.onto) w)
  par : ∀ V, (P.limit s).read (lpar V) = (P.limit s).T.par ((P.limit s).read V)
  star : ∀ V, (P.limit s).read (ρ V) = (P.limit s).T.star ((P.limit s).read V)
  cur : ∀ μ, ρ (J μ) = -(sg μ • Jb μ)
  odd : ∀ μ, lpar (Jb μ) = -Jb μ
  var : ∀ V, δb V = ρ (δ (ρ (lpar V)))

theorem mirrorAt {E : Euclid P} (f : LatticeFacts P E) (star : ∀ s, (E.o s).star = ρ) (pa : ParityIsLattice E) (m : Construct.MirrorList n) (odd : Energy.OddNames n)
    (s : Selection P.R) (B : Built s.S (E.G s) (E.o s) (P.limit s)) (α : Fin 2) :
    MirrorAt (E := E) s B (fun μ => n.J μ α) (fun μ => n.Jb μ α) (n.δ α) (n.δb α) := by
  have st (V : Label) : (P.limit s).read (ρ V) = (P.limit s).T.star ((P.limit s).read V) := by rw [B.star, star]
  refine ⟨clauses (f.points s) (f.trans s) (f.rot s) (f.der s) B, fun V => ?_, fun w hw => reflect_word (f.points s) (f.rot s) (f.refl s) B hw, fun V => ?_, st,
    fun μ => m.J μ α, fun μ => (odd μ α).2, m.δb α⟩
  · obtain ⟨V, rfl⟩ := B.onto V
    rw [← st, ← st, ρρ]
  · rw [par_read B]; exact (null_iff B _ _).1 (pa s V)

section
variable {E : Euclid P} (words : SeparatedWordsO P R' E) {s : Selection P.R} {B : Built s.S (E.G s) (E.o s) (P.limit s)} {J Jb : Fin 4 → Label} {δ δb : Module.End ℂ Label}

/-- The flux in the limit. -/
def limFlux (s : Selection P.R) (B : Built s.S (E.G s) (E.o s) (P.limit s)) (J : Fin 4 → Label) (V : Label) (g F : Test) (l : Word Label) : ℂ :=
  ∑ μ, omegaOf (kernelOf (E.G s) (P.limit s) B.onto) (rd s ((J μ, partialT μ F) :: (V, g) :: l))

include words in
theorem tiny_flux (B : Built s.S (E.G s) (E.o s) (P.limit s)) (J : Fin 4 → Label) (V : Label) {g F : Test} {l : Word Label} (p : Plateau g F (tests l)) :
    Tiny fun i N => flux R' s J V g F l i N - limFlux (E := E) s B J V g F l :=
  (Energy.tiny_sum Finset.univ fun μ _ => tiny_wordsO words s B (w := (J μ, partialT μ F) :: (V, g) :: l) (RingSplit.sep_flux p.sep p.cpt p.one p.away μ)).congr fun i N => by
    rw [Finset.sum_sub_distrib]; rfl

/-- The word of labels that is reflected into `l`, up to the order. -/
def backL (l : Word Label) : Word Label := (l.map fun p => (ρ (lpar p.1), theta p.2)).reverse

theorem rd_backL (M : MirrorAt (E := E) s B J Jb δ δb) (l : Word Label) : rd s (backL l) = back (rd s l) := by
  simp only [rd, backL, back, mirrorW, parW, List.map_reverse, List.map_map]
  refine congrArg List.reverse (congrArg (List.map · l) (funext fun p => ?_))
  simp only [Function.comp_apply, M.star, M.par]

theorem plateau_back {g F : Test} {l : Word Label} (p : Plateau g F (tests l)) : Plateau (theta g) (theta F) (tests (backL l)) := by
  have e : tests (backL l) = ((tests l).map theta).reverse := by simp [tests, backL, List.map_reverse, Function.comp_def]
  refine p.theta ?_ fun f hf => ?_
  · have h := RingSplit.sepA_cons.1 p.sep
    rw [e]
    refine RingSplit.sepA_cons.2 ⟨theta_compact h.1, fun f hf => ?_, fun f hf => ?_, List.pairwise_reverse.2 (List.pairwise_map.2 (h.2.2.2.imp fun d => (theta_disjoint d).symm))⟩
    all_goals
      rw [List.mem_reverse, List.mem_map] at hf
      obtain ⟨f, hf, rfl⟩ := hf
    · exact theta_disjoint (h.2.1 f hf)
    · exact theta_compact (h.2.2.1 f hf)
  · rw [e, List.mem_reverse, List.mem_map] at hf
    obtain ⟨f', hf', rfl⟩ := hf
    exact ⟨f', hf', rfl⟩

/-- **The flux of `J̄` is the conjugate of the reflected flux of `J`.** -/
theorem limFlux_mirror (M : MirrorAt (E := E) s B J Jb δ δb) (V : Label) {g F : Test} {l : Word Label} (p : Plateau g F (tests l)) :
    conj (limFlux (E := E) s B J (ρ (lpar V)) (theta g) (theta F) (backL l)) = limFlux (E := E) s B Jb V g F l := by
  have r := OneMap.rep_omegaOf (kernelOf (E.G s) (P.limit s) B.onto)
  have q := plateau_back p
  simp only [limFlux, map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have h1 : SepA (tests (rd s ((J μ, partialT μ (theta F)) :: (ρ (lpar V), theta g) :: backL l))) := by
    rw [tests_rd]; exact RingSplit.sep_flux q.sep q.cpt q.one q.away μ
  have h2 : SepA (tests (rd s ((Jb μ, partialT μ F) :: (V, g) :: l))) := by
    rw [tests_rd]; exact RingSplit.sep_flux p.sep p.cpt p.one p.away μ
  rw [rd_cons, rd_cons, rd_backL M, M.star, M.par] at h1 ⊢
  exact reflect_current M.cl r M.ss M.rf (by rw [← M.star, M.cur, map_neg, map_smul]) (by rw [← M.par, M.odd, map_neg]) _ _ _ _ h1 h2

end

theorem flux_mirror {E : Euclid P} (words : SeparatedWordsO P R' E) {J Jb : Fin 4 → Label} {δ δb : Module.End ℂ Label} (built : ∀ s, Built s.S (E.G s) (E.o s) (P.limit s))
    (M : ∀ s, MirrorAt (E := E) s (built s) J Jb δ δb) (d : FluxIsVariation P R' J δ) : FluxIsVariation P R' Jb δb := by
  intro s V g
  obtain ⟨c, hc⟩ := d s (ρ (lpar V)) (theta g)
  refine ⟨conj c, fun F l p => ?_⟩
  have r := OneMap.rep_omegaOf (kernelOf (E.G s) (P.limit s) (built s).onto)
  have q := plateau_back p
  have q0 := RingSplit.sepA_cons.1 q.sep
  have p0 := RingSplit.sepA_cons.1 p.sep
  -- the identity for `J` in the limit
  have e1 : limFlux (E := E) s (built s) J (ρ (lpar V)) (theta g) (theta F) (backL l) =
      omegaOf (kernelOf (E.G s) (P.limit s) (built s).onto) (rd s ((δ (ρ (lpar V)), theta g) :: backL l)) +
        c * omegaOf (kernelOf (E.G s) (P.limit s) (built s).onto) (rd s (backL l)) := by
    refine sub_eq_zero.1 (tiny_const ?_)
    refine (((hc (theta F) (backL l) q).add (tiny_flux words (built s) J (ρ (lpar V)) q).neg).add
      ((tiny_wordsO words s (built s) (w := (δ (ρ (lpar V)), theta g) :: backL l) q.sep).add
        (Split.Tiny.smul (tiny_wordsO words s (built s) (w := backL l) q0.2.2) c))).congr fun i N => ?_
    ring
  -- its mirror
  have e2 : limFlux (E := E) s (built s) Jb V g F l = omegaOf (kernelOf (E.G s) (P.limit s) (built s).onto) (rd s ((δb V, g) :: l)) +
        conj c * omegaOf (kernelOf (E.G s) (P.limit s) (built s).onto) (rd s l) := by
    have h1 : SepA (tests (rd s ((δ (ρ (lpar V)), theta g) :: backL l))) := by rw [tests_rd]; exact q.sep
    have h2 : SepA (tests (rd s l)) := by rw [tests_rd]; exact p0.2.2
    rw [← limFlux_mirror (M s) V p, e1, map_add, map_mul, rd_cons, rd_backL (M s)]
    rw [rd_cons, rd_backL (M s)] at h1
    rw [reflect_front (M s).cl r (M s).ss (M s).rf _ _ _ h1, reflect_back (M s).cl r (M s).ss (M s).rf _ h2, rd_cons, (M s).var, (M s).star]
  refine ((tiny_flux words (built s) Jb V p).add ((tiny_wordsO words s (built s) (w := (δb V, g) :: l) p.sep).add
    (Split.Tiny.smul (tiny_wordsO words s (built s) (w := l) p0.2.2) (conj c))).neg).congr fun i N => ?_
  rw [e2]; ring

theorem decay_mirror {E : Euclid P} (words : SeparatedWordsO P R' E) {J Jb : Fin 4 → Label} {δ δb : Module.End ℂ Label} (built : ∀ s, Built s.S (E.G s) (E.o s) (P.limit s))
    (M : ∀ s, MirrorAt (E := E) s (built s) J Jb δ δb) (d : SmallFlux P R' J) : SmallFlux P R' Jb := by
  intro s e0 V g hg ε ε0
  obtain ⟨F, p, h⟩ := d s e0 (ρ (lpar V)) (theta g) (theta_compact hg) (ε / 3) (by positivity)
  have q : Plateau g (theta F) (tests ([] : Word Label)) := by
    have := plateau_back (l := []) p; rwa [theta_theta] at this
  have t : Tiny fun i N => flux R' s J (ρ (lpar V)) (theta g) F [] i N - limFlux (E := E) s (built s) J (ρ (lpar V)) (theta g) F [] := tiny_flux words (built s) J _ (l := []) p
  have e : conj (limFlux (E := E) s (built s) J (ρ (lpar V)) (theta g) F []) = limFlux (E := E) s (built s) Jb V g (theta F) [] := by
    have := limFlux_mirror (M s) V q; rwa [theta_theta] at this
  refine ⟨theta F, q, ?_⟩
  filter_upwards [h, t (ε / 3) (by positivity), tiny_flux words (built s) Jb V q (ε / 3) (by positivity)] with i a b c
  filter_upwards [a, b, c] with N a b c
  have n1 : ‖limFlux (E := E) s (built s) J (ρ (lpar V)) (theta g) F []‖ < ε / 3 + ε / 3 := by
    calc _ = ‖flux R' s J (ρ (lpar V)) (theta g) F [] i N - (flux R' s J (ρ (lpar V)) (theta g) F [] i N - limFlux (E := E) s (built s) J (ρ (lpar V)) (theta g) F [])‖ := by rw [sub_sub_cancel]
      _ ≤ _ := norm_sub_le _ _
      _ < _ := add_lt_add a b
  have n2 : ‖limFlux (E := E) s (built s) Jb V g (theta F) []‖ < ε / 3 + ε / 3 := by rw [← e, Complex.norm_conj]; exact n1
  calc ‖flux R' s Jb V g (theta F) [] i N‖ = ‖(flux R' s Jb V g (theta F) [] i N - limFlux (E := E) s (built s) Jb V g (theta F) []) + limFlux (E := E) s (built s) Jb V g (theta F) []‖ := by rw [sub_add_cancel]
    _ ≤ _ := norm_add_le _ _
    _ < ε := by linarith

/-- **`WardBeside` from its half for `J`.** -/
theorem wardBeside_of_half {E : Euclid P} (words : SeparatedWordsO P R' E) (f : LatticeFacts P E) (built : ∀ s, Built s.S (E.G s) (E.o s) (P.limit s)) (star : ∀ s, (E.o s).star = ρ)
    (pa : ParityIsLattice E) (m : Construct.MirrorList n) (odd : Energy.OddNames n) (w : WardBesideHalf P R' n) : WardBeside P R' n := fun α =>
  ⟨w α, flux_mirror words built (fun s => mirrorAt f star pa m odd s (built s) α) (w α)⟩

/-- **`OuterDecay` from its half for `J`.** -/
theorem outerDecay_of_half {E : Euclid P} (words : SeparatedWordsO P R' E) (f : LatticeFacts P E) (built : ∀ s, Built s.S (E.G s) (E.o s) (P.limit s)) (star : ∀ s, (E.o s).star = ρ)
    (pa : ParityIsLattice E) (m : Construct.MirrorList n) (odd : Energy.OddNames n) (o : OuterDecayHalf P R' n) : OuterDecay P R' n := fun α =>
  ⟨o α, decay_mirror words built (fun s => mirrorAt f star pa m odd s (built s) α) (o α)⟩

/-- `descends_of_ward` from the half for `J`: only this half was used there. -/
theorem descends_of_half {E : Euclid P} (words : SeparatedWordsO P R' E) (f : LatticeFacts P E) (built : ∀ s, ∃ M, Built s.S (E.G s) (E.o s) M) (w : WardBesideHalf P R' n) :
    Construct.VariationDescends E n := by
  intro s α V hV
  choose l B using built
  exact null_of_flux (P := NameList.withLimit P l) (R' := R') (E := ⟨E.o, E.G⟩) words (w α) s (B s) (clauses (f.points s) (f.trans s) (f.rot s) (f.der s) (B s)) hV

end LatticeDag.Ordered
