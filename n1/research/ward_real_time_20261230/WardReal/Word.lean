import LatticeDag.XiSymmetry

/-! # The Ward identity at any place of a word

`Ward` has the current and the field in front of the word. The exchange rules move both to any place. For this the variation `δ` must be odd; the Ward
identity and the invariance under a turn by `2π` imply it. -/

noncomputable section

open scoped SchwartzMap Topology Classical
open MeasureTheory Filter Set Function GoT GoT.Theory LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Xi

namespace WardReal

variable {T : Theory} {K : Ker T.L} {ω : Word T.L → ℂ} {J : Fin 4 → T.L} {δ : Module.End ℂ T.L}

/-- A cutoff function that is 1 near the support of `g` and stays away from the supports of the other test functions. -/
theorem exists_plateau_off {g : Test} {l : List Test} (h : SepA (g :: l)) : ∃ F : Test, HasCompactSupport F ∧
    (∃ O, IsOpen O ∧ tsupport g ⊆ O ∧ ∀ x ∈ O, F x = 1) ∧ ∀ f ∈ l, Disjoint (tsupport F) (tsupport f) := by
  have h0 := sepA_cons.1 h
  have cl : IsClosed (⋃ f ∈ l.toFinset, tsupport (f : Test)) := isClosed_biUnion_finset fun f _ => isClosed_tsupport _
  obtain ⟨F, cF, sF, F1, -⟩ := Band.exists_cutoff (K := tsupport g) h0.1.1 cl.isOpen_compl (by
    intro x hx hx'
    simp only [Set.mem_iUnion, List.mem_toFinset] at hx'
    obtain ⟨f, hf, hxf⟩ := hx'
    exact Set.disjoint_left.1 (h0.1.2 f hf) hx hxf)
  refine ⟨F, cF, mem_nhdsSet_iff_exists.1 F1, fun f hf => ?_⟩
  rw [Set.disjoint_left]
  intro x hx hxf
  exact sF hx (Set.mem_biUnion (List.mem_toFinset.2 hf) hxf)

/-- The word with the derivative of the cutoff function has separated supports. -/
theorem sep_flux {F g : Test} {l : List Test} (h : SepA (g :: l)) (cF : HasCompactSupport F)
    (p : ∃ O, IsOpen O ∧ tsupport g ⊆ O ∧ ∀ x ∈ O, F x = 1) (far : ∀ f ∈ l, Disjoint (tsupport F) (tsupport f)) (μ : Fin 4) :
    SepA (partialT μ F :: g :: l) := by
  obtain ⟨O, hO, gO, O1⟩ := p
  refine sepA_cons.2 ⟨⟨partial_compact cF, fun f hf => ?_⟩, h⟩
  rcases List.mem_cons.1 hf with rfl | hf
  · exact (partial_away hO O1).mono_right gO
  · exact (far f hf).mono_left (partial_support μ F)

theorem sepA_perm {l l' : List Test} (p : l.Perm l') (h : SepA l) : SepA l' :=
  ⟨fun f hf => h.1 f (p.mem_iff.2 hf), (p.pairwise_iff fun {_ _} h => h.symm).1 h.2⟩

section
variable (cl : Clauses T K) (r : Rep K ω) (oJ : ∀ μ, T.par (J μ) = -J μ) (w : Ward T ω J δ)
include cl r

/-- A turn by `2π` does not change a word. -/
theorem turn (l : Word T.L) (hs : SepA (tests l)) : ω (l.map fun p => (T.par p.1, p.2)) = ω l := by
  refine rotate cl r (-1) (-1) neg_one_unitary neg_one_unitary l _ ?_ hs
  rw [List.forall₂_map_right_iff]
  refine List.forall₂_same.2 fun p _ => ⟨rfl, fun x x' h => ?_⟩
  have : x' = x := euc_inj (by rw [h]; simp)
  rw [this]

include oJ w in
/-- **The variation is odd.** -/
theorem delta_odd (V : T.L) : T.par (δ V) = -δ (T.par V) := by
  by_contra n
  have rl := rules cl r
  obtain ⟨g, l, hs, hn⟩ := separating cl r (T.par (δ V) + δ (T.par V)) fun e => n (eq_neg_of_add_eq_zero_left e)
  have hs' : SepA (g :: tests l) := by simpa [tests] using hs
  obtain ⟨F, cF, pF, far⟩ := exists_plateau_off hs'
  have sd := sep_flux hs' cF pF far
  let l' : Word T.L := l.map fun p => (T.par p.1, p.2)
  have t' : tests l' = tests l := by simp [l', tests, List.map_map, comp_def]
  have back : (l'.map fun p => (T.par p.1, p.2)) = l := by
    simp only [l', List.map_map]
    conv_rhs => rw [← List.map_id l]
    exact List.map_congr_left fun p _ => by simp [Xi.par_par]
  have t1 := turn cl r ((δ V, g) :: l') (show SepA (g :: tests l') by rw [t']; exact hs')
  simp only [List.map_cons, back] at t1
  have w1 := w V g F l' (show SepA (g :: tests l') by rw [t']; exact hs') cF pF (by rw [t']; exact far)
  have w2 := w (T.par V) g F l (by simpa [tests] using hs') cF pF far
  have s (μ : Fin 4) : ω ((J μ, partialT μ F) :: (V, g) :: l') = -ω ((J μ, partialT μ F) :: (T.par V, g) :: l) := by
    have t2 := turn cl r ((J μ, partialT μ F) :: (V, g) :: l') (show SepA (partialT μ F :: g :: tests l') by rw [t']; exact sd μ)
    simp only [List.map_cons, back, oJ] at t2
    rw [← t2]
    have := rl.smul [] ((T.par V, g) :: l) (J μ) (-1) (partialT μ F) (by simpa [tests] using sd μ)
    simpa using this
  simp only [s, Finset.sum_neg_distrib, w2] at w1
  have a := Rules.add rl [] l (T.par (δ V)) (δ (T.par V)) g (by simpa [tests] using hs')
  simp only [List.nil_append] at a
  exact hn (by rw [a, t1, ← w1]; ring)

include oJ w in
/-- The Ward identity for a homogeneous label, behind any other labels. -/
theorem ward_homg {V : T.L} (hV : Homg T V) (g F : Test) (cF : HasCompactSupport F) (pF : ∃ O, IsOpen O ∧ tsupport g ⊆ O ∧ ∀ x ∈ O, F x = 1) :
    ∀ (l₁ l₂ : Word T.L), SepA (g :: tests (l₁ ++ l₂)) → (∀ f ∈ tests (l₁ ++ l₂), Disjoint (tsupport F) (tsupport f)) →
      ∑ μ, ω (l₁ ++ (J μ, partialT μ F) :: (V, g) :: l₂) = ω (l₁ ++ (δ V, g) :: l₂) := by
  have rl := rules cl r
  intro l₁
  induction l₁ using List.reverseRecOn with
  | nil => exact fun l₂ hs far => w V g F l₂ (by simpa [tests] using hs) cF pF far
  | append_singleton l p ih =>
    intro l₂ hs far
    obtain ⟨P, f⟩ := p
    simp only [List.append_assoc, List.singleton_append] at hs far ⊢
    have sd := sep_flux hs cF pF far
    have T0 (X Y : T.L) (μ) : SepA (tests (l ++ (P, f) :: (X, partialT μ F) :: (Y, g) :: l₂)) := sepA_perm (by
      simp only [tests, List.map_append, List.map_cons]
      exact (List.perm_iff_count.2 fun a => by simp [List.count_append, List.count_cons]; ring)) (sd μ)
    have T1 (Q X Y : T.L) (μ) : SepA (tests (l ++ (X, partialT μ F) :: (Q, f) :: (Y, g) :: l₂)) := sepA_perm (by
      simp only [tests, List.map_append, List.map_cons]
      exact (List.perm_iff_count.2 fun a => by simp [List.count_append, List.count_cons]; ring)) (sd μ)
    have T2 (Q Y : T.L) : SepA (tests (l ++ (Q, f) :: (Y, g) :: l₂)) := sepA_perm (by
      simp only [tests, List.map_append, List.map_cons]
      exact (List.perm_iff_count.2 fun a => by simp [List.count_append, List.count_cons]; ring)) hs
    have cons (l' : Word T.L) (x : T.L × Test) (l'' : Word T.L) : l' ++ x :: l'' = (l' ++ [x]) ++ l'' := by simp
    -- homogeneous
    have H (Q : T.L) (hQ : Homg T Q) : ∑ μ, ω (l ++ (Q, f) :: (J μ, partialT μ F) :: (V, g) :: l₂) = ω (l ++ (Q, f) :: (δ V, g) :: l₂) := by
      have IH := ih ((Q, f) :: l₂) (by simpa [tests] using hs) (by simpa [tests] using far)
      rcases hQ with e | e
      · have a (μ) := rl.even l ((V, g) :: l₂) Q (J μ) f (partialT μ F) (by simpa [tests] using T0 (J μ) V μ) e
        have b (μ) := rl.even (l ++ [(J μ, partialT μ F)]) l₂ Q V f g (by simpa [tests] using T1 Q (J μ) V μ) e
        have c := rl.even l l₂ Q (δ V) f g (by simpa [tests] using T2 Q (δ V)) e
        simp only [List.append_assoc, List.singleton_append] at b
        simp only [a, b, c, IH]
      · have a (μ) := rl.odd l ((V, g) :: l₂) Q (J μ) f (partialT μ F) (by simpa [tests] using T0 (J μ) V μ) e (oJ μ)
        rcases hV with v | v
        · have dV : T.par (δ V) = -δ V := by rw [delta_odd cl r oJ w, v]
          have b (μ) := rl.even (l ++ [(J μ, partialT μ F)]) ((l₂)) V Q g f (by
            have := T1 Q (J μ) V μ
            refine sepA_perm ?_ this
            simp only [tests, List.map_append, List.map_cons]
            exact (List.perm_iff_count.2 fun a => by simp [List.count_append, List.count_cons]; ring)) v
          have c := rl.odd l l₂ Q (δ V) f g (by simpa [tests] using T2 Q (δ V)) e dV
          simp only [List.append_assoc, List.singleton_append] at b
          simp only [a, c, ← b, Finset.sum_neg_distrib, IH]
        · have dV : T.par (δ V) = δ V := by rw [delta_odd cl r oJ w, v, map_neg, neg_neg]
          have b (μ) := rl.odd (l ++ [(J μ, partialT μ F)]) l₂ Q V f g (by simpa [tests] using T1 Q (J μ) V μ) e v
          have c := rl.even l l₂ (δ V) Q g f (by
            refine sepA_perm ?_ (T2 Q (δ V))
            simp only [tests, List.map_append, List.map_cons]
            exact (List.perm_iff_count.2 fun a => by simp [List.count_append, List.count_cons]; ring)) dV
          simp only [List.append_assoc, List.singleton_append] at b
          simp only [a, b, neg_neg, IH, c]
    have split : P = (1 / 2 : ℂ) • (P + T.par P) + (1 / 2 : ℂ) • (P - T.par P) := by
      rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ, smul_smul]; norm_num
    have h1 := H ((1 / 2 : ℂ) • (P + T.par P)) (.inl (by rw [map_smul, map_add, Xi.par_par, add_comm]))
    have h2 := H ((1 / 2 : ℂ) • (P - T.par P)) (.inr (by rw [map_smul, map_sub, Xi.par_par, ← smul_neg, neg_sub]))
    have s (l' : Word T.L) (hd : ∀ Q, SepA (tests (l ++ (Q, f) :: l'))) : ω (l ++ (P, f) :: l') =
        ω (l ++ ((1 / 2 : ℂ) • (P + T.par P), f) :: l') + ω (l ++ ((1 / 2 : ℂ) • (P - T.par P), f) :: l') := by
      conv_lhs => rw [split]
      exact Rules.add rl l l' _ _ f (hd _)
    rw [s _ fun Q => by simpa [tests] using T2 Q (δ V), ← h1, ← h2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun μ _ => s _ fun Q => by simpa [tests] using T0 (J μ) V μ

end

end WardReal
