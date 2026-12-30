import Board.Leaf
import LatticeDag.Chessboard

/-!
# The leaf `Chessboard`

`chessboard`: the bound of many fields on the torus gives the bound of one operator, for each programme.
-/

open Filter Topology GoT LatticeGap Function LatticeDag LatticeDag.BoundsSplit LatticeDag.FieldNodes ComplexConjugate

noncomputable section
namespace Board

/-- The norm of a test function in the bound. -/
def pn (r : ℕ) (f : Test) : ℝ := (Finset.Iic (r, r)).sup (schwartzSeminormFamily ℂ E4 ℂ) f

theorem pn_nonneg (r : ℕ) (f : Test) : 0 ≤ pn r f := apply_nonneg _ _

theorem pn_mono {r r' : ℕ} (h : r ≤ r') (f : Test) : pn r f ≤ pn r' f :=
  (Finset.sup_mono (f := schwartzSeminormFamily ℂ E4 ℂ) (Finset.Iic_subset_Iic.2 (Prod.mk_le_mk.2 ⟨h, h⟩))) f

section
variable {P : Programme} (s : Selection P.R) (o : Ops)

/-- The square of the norm of a sum of words. -/
def nm {n : ℕ} (c : Fin n → ℂ) (F : Fin n → Pos) : ℝ := (∑ i, ∑ j, conj (c i) * c j * ip s o (F i).1 (F j).1).re

/-- The matrix elements of the field `(V, h)`. -/
def el (ε : ℝ) (V : Label) (h : Test) {n m : ℕ} (c : Fin n → ℂ) (d : Fin m → ℂ) (F : Fin n → Pos) (K : Fin m → Pos) : ℂ :=
  ∑ i, ∑ j, conj (c i) * d j * val s.S (rf o (later ε (F i).1) ++ (V, h) :: later ε (K j).1)

/-- The bound of one label. -/
def OB (V : Label) : Prop := ∃ (N r : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ ε, 0 < ε → ε ≤ 1 → ∀ h : Test, HasCompactSupport h → (∀ x ∈ tsupport h, |x 0| ≤ ε / 2) →
  ∀ (n m : ℕ) (c : Fin n → ℂ) (d : Fin m → ℂ) (F : Fin n → Pos) (K : Fin m → Pos),
    ‖el s o ε V h c d F K‖ ≤ C / ε ^ N * pn r h * √(nm s o c F) * √(nm s o d K)

variable {s o}

theorem el_ordered {ε : ℝ} (hε : 0 < ε) {h : Test} (hc : HasCompactSupport h) (hs : ∀ x ∈ tsupport h, |x 0| ≤ ε / 2) (V : Label) (F K : Pos) :
    Ordered (rf o (later ε F.1) ++ (V, h) :: later ε K.1) := by
  have h1 := later_positive hε.le F.2
  have h2 := later_positive hε.le K.2
  refine ordered_append (rf_ordered h1.1) ⟨fun p hp => ?_, List.pairwise_cons.2 ⟨fun q hq x hx y hy => ?_, h2.1.2⟩⟩ fun p hp q hq x hx y hy => ?_
  · rcases List.mem_cons.1 hp with rfl | hp
    · exact hc
    · exact h2.1.1 p hp
  · obtain ⟨r, hr, w, hw, e⟩ := later_supp hq hy
    have := (abs_le.1 (hs x hx)).2
    have := K.2.2 r hr w hw
    linarith
  · obtain ⟨p', hp', x', hx', e1⟩ := rf_supp hp hx
    obtain ⟨r, hr, w, hw, e⟩ := later_supp hp' hx'
    have h3 := F.2.2 r hr w hw
    rcases List.mem_cons.1 hq with rfl | hq
    · have := (abs_le.1 (hs y hy)).1; linarith
    · obtain ⟨r', hr', w', hw', e'⟩ := later_supp hq hy
      have := K.2.2 r' hr' w' hw'
      linarith

theorem OB.zero : OB s o 0 := by
  refine ⟨0, 0, 0, le_rfl, fun ε hε _ h hc hs n m c d F K => ?_⟩
  have : el s o ε 0 h c d F K = 0 := by
    unfold el
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [val_zero_label s (el_ordered hε hc hs 0 (F i) (K j)), mul_zero]
  rw [this, norm_zero]; simp

theorem OB.comb {V W : Label} (hV : OB s o V) (hW : OB s o W) (a : ℂ) : OB s o (a • V + W) := by
  obtain ⟨N₁, r₁, C₁, c1, h1⟩ := hV
  obtain ⟨N₂, r₂, C₂, c2, h2⟩ := hW
  refine ⟨max N₁ N₂, max r₁ r₂, ‖a‖ * C₁ + C₂, by positivity, fun ε hε hε1 h hc hs n m c d F K => ?_⟩
  have e : el s o ε (a • V + W) h c d F K = a * el s o ε V h c d F K + el s o ε W h c d F K := by
    unfold el
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [val_label s a (el_ordered hε hc hs V (F i) (K j))]; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have mono : ∀ {N r : ℕ} {C : ℝ}, 0 ≤ C → N ≤ max N₁ N₂ → r ≤ max r₁ r₂ → C / ε ^ N * pn r h * √(nm s o c F) * √(nm s o d K) ≤
      C / ε ^ max N₁ N₂ * pn (max r₁ r₂) h * √(nm s o c F) * √(nm s o d K) := fun {N r C} hC hN hr => by
    have a1 : C / ε ^ N ≤ C / ε ^ max N₁ N₂ := div_le_div_of_nonneg_left hC (by positivity) (pow_le_pow_of_le_one hε.le hε1 hN)
    have := mul_le_mul a1 (pn_mono hr h) (pn_nonneg _ _) (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have b1 := (h1 ε hε hε1 h hc hs n m c d F K).trans (mono c1 (le_max_left _ _) (le_max_left _ _))
  have b2 := (h2 ε hε hε1 h hc hs n m c d F K).trans (mono c2 (le_max_right _ _) (le_max_right _ _))
  refine (add_le_add (mul_le_mul_of_nonneg_left b1 (norm_nonneg a)) b2).trans_eq ?_
  ring

theorem el_sum {ε : ℝ} (hε : 0 < ε) {h : Test} (hc : HasCompactSupport h) (hs : ∀ x ∈ tsupport h, |x 0| ≤ ε / 2) (W : Label) {ι : Type} (g : ι → Test)
    (hg : ∀ i, tsupport (g i) ⊆ tsupport h) (J : Finset ι) (e : h = ∑ l ∈ J, g l) {n m : ℕ} (c : Fin n → ℂ) (d : Fin m → ℂ) (F : Fin n → Pos) (K : Fin m → Pos) :
    el s o ε W h c d F K = ∑ l ∈ J, el s o ε W (g l) c d F K := by
  classical
  have key : ∀ I : Finset ι, tsupport ((∑ l ∈ I, g l : Test) : E4 → ℂ) ⊆ tsupport h ∧ ∀ F K : Pos,
      val s.S (rf o (later ε F.1) ++ (W, ∑ l ∈ I, g l) :: later ε K.1) = ∑ l ∈ I, val s.S (rf o (later ε F.1) ++ (W, g l) :: later ε K.1) := by
    intro I
    have ord : ∀ {f : Test}, tsupport f ⊆ tsupport h → ∀ F K : Pos, Ordered (rf o (later ε F.1) ++ (W, f) :: later ε K.1) := fun {f} hf F K =>
      ordered_slot (el_ordered hε hc hs W F K) hf
    induction I using Finset.induction_on with
    | empty =>
      have z : tsupport ((0 : Test) : E4 → ℂ) ⊆ tsupport h := by
        have : ((0 : Test) : E4 → ℂ) = fun _ => 0 := rfl
        rw [this]; unfold tsupport; simp
      rw [Finset.sum_empty]
      exact ⟨z, fun F K => by rw [Finset.sum_empty]; exact val_zero_test s (ord z F K)⟩
    | insert i I hi ih =>
      rw [Finset.sum_insert hi]
      have z := tsupport_sum (hg i) ih.1
      refine ⟨z, fun F K => ?_⟩
      rw [Finset.sum_insert hi, ← ih.2, ← one_mul (val s.S (_ ++ (W, g i) :: _))]
      refine val_slot s (ord (hg i) F K) (ord ih.1 F K) (ord z F K) fun i' N => ?_
      rw [one_smul]; exact field_add_right P.R i' N W _ _
  unfold el
  refine Eq.symm (Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => ?_)))
  have := (key J).2 (F i) (K j)
  rw [← e] at this
  rw [this, Finset.mul_sum]

/-- The constants of all pieces together. -/
theorem final_constant {A B E C Cs e c₀ ε p : ℝ} {k r : ℕ} (hE : 0 < E) (hCs : 0 ≤ Cs) (he : 0 < e) (hp : 0 ≤ p) (hB : 0 ≤ B)
    (h1 : A ≤ E * (1 + |C|) * (4 / e) ^ k) (h2 : B ≤ Cs * (4 / e) ^ r * p) (h3 : 4 / e ≤ 4 / c₀ / ε) :
    2 * A * B ≤ 2 * E * (1 + |C|) * Cs * (4 / c₀) ^ (k + r) / ε ^ (k + r) * p := by
  have s1 : 2 * A * B ≤ 2 * (E * (1 + |C|) * (4 / e) ^ k) * (Cs * (4 / e) ^ r * p) := mul_le_mul (by linarith) h2 hB (by positivity)
  have s2 : 2 * (E * (1 + |C|) * (4 / e) ^ k) * (Cs * (4 / e) ^ r * p) = 2 * E * (1 + |C|) * Cs * p * (4 / e) ^ (k + r) := by rw [pow_add]; ring
  have s3 : (4 / e) ^ (k + r) ≤ (4 / c₀) ^ (k + r) / ε ^ (k + r) := by rw [← div_pow]; exact pow_le_pow_left₀ (by positivity) h3 _
  have s4 := mul_le_mul_of_nonneg_left s3 (show 0 ≤ 2 * E * (1 + |C|) * Cs * p by positivity)
  rw [s2] at s1
  refine (s1.trans s4).trans_eq ?_
  ring

variable {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes P.tr} {G : Points}

set_option maxHeartbeats 1000000 in
theorem label_le (L : Leaves P.R z D) (hT : SeamTranslation D) (hMF : ManyFields D) (h : PointClauses s.S G o) (hr : ReflectionClauses s.S G o)
    (ht : TranslationClause G) (hA : ∀ V, D.θ 0 V - o.star V ∈ null G) {W : Label} (hW : W ∈ D.G) : OB s o W := by
  classical
  obtain ⟨𝓥, w1, w2, w3⟩ := L.conventions.orbit W hW
  obtain ⟨C₁, K₁, r₁, hc₁⟩ := exists_const hMF 𝓥 w2
  obtain ⟨m, hm0, hcells⟩ := L.grid.cells 0
  obtain ⟨Cs, hCs, hsp⟩ := exists_split r₁
  have ha := L.grid.pos
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => by rw [h] at hm0; simp at hm0
  set ℓ := 2 * m * D.a₀ with hℓ
  have ℓ0 : 0 < ℓ := by rw [hℓ]; linarith
  set E := Real.exp (|C₁| * ℓ ^ 4) with hE
  have E0 : 0 < E := Real.exp_pos _
  set c₀ := ℓ / (2 * (2 * ℓ + 1)) with hc₀
  have c0 : 0 < c₀ := by positivity
  refine ⟨K₁ + (r₁ + 8), r₁ + 8, 2 * E * (1 + |C₁|) * Cs * (4 / c₀) ^ (K₁ + (r₁ + 8)), by positivity, fun ε hε hε1 f hc hs n k c d F K => ?_⟩
  -- the size of the pieces
  obtain ⟨M, hM1, hM2⟩ : ∃ M : ℕ, 2 * ℓ / ε ≤ M ∧ (M : ℝ) < 2 * ℓ / ε + 1 := ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  have M0 : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hM1
  have hM : 0 < M := by exact_mod_cast M0
  rw [div_le_iff₀ hε] at hM1
  have hM3 : M * ε < 2 * ℓ + 1 := by
    have := mul_lt_mul_of_pos_right hM2 hε
    rw [add_mul, div_mul_cancel₀ _ hε.ne'] at this
    linarith
  set e := ℓ / (2 * M) with he
  have e0' : 0 < e := by positivity
  have eM : ℓ = 2 * M * e := by rw [he]; field_simp
  have e4 : 4 * e ≤ ε := by
    have : M * (4 * e) ≤ M * ε := by rw [show M * (4 * e) = 2 * (2 * M * e) by ring, ← eM]; exact hM1
    exact le_of_mul_le_mul_left this M0
  have ec : c₀ * ε ≤ e := by
    rw [hc₀, he, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have q1 : 1 ≤ 4 / e := by rw [le_div_iff₀ e0']; linarith
  have q2 : 4 / e ≤ 4 / c₀ / ε := by rw [div_div]; exact div_le_div_of_nonneg_left (by norm_num) (by positivity) ec
  set A := E * max 1 (|C₁| / (e / 4) ^ K₁) with hAdef
  have A0 : 0 < A := by positivity
  have A1 : A ≤ E * (1 + |C₁|) * (4 / e) ^ K₁ := by
    rw [hAdef, mul_assoc]
    refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) E0.le
    · exact one_le_mul_of_one_le_of_one_le (by linarith [abs_nonneg C₁]) (one_le_pow₀ q1)
    · have : |C₁| / (e / 4) ^ K₁ = |C₁| * (4 / e) ^ K₁ := by rw [div_eq_mul_inv, ← inv_pow, inv_div]
      rw [this]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  let κ : Kind := ⟨𝓥, r₁, e / 4, A⟩
  have hκ : Constants D ℓ (fun _ : Unit => κ) (fun _ => C₁) fun _ => K₁ :=
    ⟨fun _ => w2, fun _ => w3, fun _ => ⟨by show 0 < e / 4; positivity, by show e / 4 ≤ 1; linarith⟩, fun _ => hc₁, fun _ => le_rfl⟩
  obtain ⟨J, x, g, b, hf, hg, hb, hsum⟩ := hsp f hc (e / 4) (by positivity) (by linarith)
  set R := √(nm s o c F) * √(nm s o d K) with hR
  have R0 : 0 ≤ R := by positivity
  -- one piece
  have piece : ∀ l, ‖el s o ε W (g l) c d F K‖ ≤ 2 * A * b l * R := by
    intro l
    have gc : HasCompactSupport (g l) := hc.isCompact.of_isClosed_subset (isClosed_tsupport _) (hg l).1
    rcases (tsupport (g l)).eq_empty_or_nonempty with he0 | hne
    · have g0 : g l = 0 := SchwartzMap.ext fun x => image_eq_zero_of_nmem_tsupport (by rw [he0]; exact Set.not_mem_empty x)
      have : el s o ε W (g l) c d F K = 0 := by
        unfold el
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        have := el_ordered (o := o) hε gc (fun x hx => hs x ((hg l).1 hx)) W (F i) (K j)
        rw [g0] at this ⊢
        rw [val_zero_test s this, mul_zero]
      rw [this, norm_zero]
      have := (hb l).1
      positivity
    · have b0 : 0 < b l := by
        rcases (hb l).1.eq_or_lt with h0 | h0
        · exfalso
          have h1 : SchwartzMap.seminorm ℂ 0 0 (g l) ≤ 0 := by rw [h0]; exact (hb l).2 0 (Nat.zero_le _)
          have h2 : tsupport (g l) = ∅ := by
            rw [tsupport_eq_empty_iff]
            funext x
            have := (SchwartzMap.le_seminorm ℂ 0 0 (g l) x).trans h1
            rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
            exact norm_le_zero_iff.1 this
          rw [h2] at hne; exact Set.not_nonempty_empty hne
        · exact h0
      obtain ⟨x₀, hx₀⟩ := hne
      have t1 := abs_le.1 (hs x₀ ((hg l).1 hx₀))
      have t2 := abs_le.1 ((hg l).2 x₀ hx₀ 0)
      set t := x l 0 with ht'
      set β := x l - t • e0 with hβ
      have β0 : β 0 = 0 := by rw [hβ, PiLp.sub_apply, e0_apply, if_pos rfl, ← ht', sub_self]
      have gβ : ∀ y ∈ tsupport (g l), ∀ μ, |y μ - (t • e0 + β) μ| ≤ e / 4 := by
        rw [hβ, add_sub_cancel]; exact (hg l).2
      have gβ' : ∀ y ∈ tsupport (shiftT ((-t) • e0) (g l)), ∀ μ, |y μ - β μ| ≤ e / 4 := fun y hy μ => by
        have := gβ _ (shiftT_supp hy) μ
        rw [PiLp.sub_apply, PiLp.add_apply, neg_smul, PiLp.neg_apply] at this
        convert this using 2; ring
      have := piece_le s h hr ht e0' (ε := ε) (t := t) (by linarith [t1.1, t2.1, t2.2]) (by linarith [t1.2, t2.1, t2.2]) (W := W) gβ β0 gc
        (X := 2 * A * b l) (by positivity)
        (chain_le L hT hMF hm hcells hM eM e0' (by linarith) (κ₁ := κ) rfl hκ w1 gβ' β0 (compact_shift gc _) (tsupport_shift _ ⟨x₀, hx₀⟩) b0
          (fun j hj => (shiftT_norm _ _ j).trans ((hb l).2 j hj)) s h ht (hA W)) c d F K
      rw [mul_assoc] at this
      exact this
  -- the sum
  rw [el_sum hε hc hs W g (fun l => (hg l).1) J hf]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => piece l)).trans ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc _ √(nm s o c F)]
  refine mul_le_mul_of_nonneg_right ?_ R0
  have p1 : (Finset.Iic (8, r₁)).sup (schwartzSeminormFamily ℂ E4 ℂ) f ≤ pn (r₁ + 8) f :=
    (Finset.sup_mono (f := schwartzSeminormFamily ℂ E4 ℂ) (Finset.Iic_subset_Iic.2 (Prod.mk_le_mk.2 ⟨by omega, by omega⟩))) f
  have p0 := pn_nonneg (r₁ + 8) f
  have b1 : ∑ l ∈ J, b l ≤ Cs * (4 / e) ^ (r₁ + 8) * pn (r₁ + 8) f := by
    refine hsum.trans ?_
    have : Cs / (e / 4) ^ (r₁ + 8) = Cs * (4 / e) ^ (r₁ + 8) := by rw [div_eq_mul_inv, ← inv_pow, inv_div]
    rw [this]
    exact mul_le_mul_of_nonneg_left p1 (by positivity)
  have b2 : 0 ≤ ∑ l ∈ J, b l := Finset.sum_nonneg fun l _ => (hb l).1
  exact final_constant E0 hCs e0' p0 b2 A1 b1 q2

end

/-- **The leaf `Chessboard`.** -/
theorem chessboard (P : Programme) (E : Euclid P) : Chessboard P E := by
  intro z D L hT hA hP hTr hRf hMF s V
  have key : ∀ V ∈ Submodule.span ℂ D.G, OB s (E.o s) V := fun V hV => by
    induction hV using Submodule.span_induction with
    | mem V hV => exact label_le L hT hMF (hP s) (hRf s) (hTr s) (hA s) hV
    | zero => exact OB.zero
    | add V W _ _ i1 i2 => have := i1.comb i2 1; rwa [one_smul] at this
    | smul c V _ i1 => have := i1.comb OB.zero c; rwa [add_zero] at this
  obtain ⟨N, r, C, -, h⟩ := key V (by rw [L.conventions.span]; trivial)
  refine ⟨N, C, Finset.Iic (r, r), fun ε hε hε1 f hc hs n m c d F F' E₁ K K' E₂ hF hK => ?_⟩
  have e1 : ∀ i, E₁ i = rf (E.o s) (later ε (F i)) := fun i => by
    obtain ⟨L', h1, h2⟩ := (hF i).2.2
    rw [eq_rf h2, eq_moved h1]; rfl
  have e2 : ∀ j, E₂ j = later ε (K j) := fun j => eq_moved (hK j).2.2
  have e3 : ∀ i, F' i = rf (E.o s) (F i) := fun i => eq_rf (hF i).2.1
  have e4 : ∀ j, K' j = rf (E.o s) (K j) := fun j => eq_rf (hK j).2.1
  have := h ε hε hε1 f hc hs n m c d (fun i => ⟨F i, (hF i).1⟩) fun j => ⟨K j, (hK j).1⟩
  unfold form
  simp only [e1, e2, e3, e4]
  exact this

end Board
