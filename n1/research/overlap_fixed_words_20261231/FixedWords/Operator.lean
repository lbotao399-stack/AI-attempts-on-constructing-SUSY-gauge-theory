import FixedWords.Chain
import Board.Final

/-! The physical operator estimate from the selected correlations (Board.Final), without a uniform cutoff over words. -/

noncomputable section

open Filter Topology GoT LatticeGap Function MeasureTheory
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact

namespace FixedWords

open Filter Topology GoT LatticeGap Function LatticeDag LatticeDag.BoundsSplit LatticeDag.FieldNodes ComplexConjugate
open Board

variable {P : Programme} (s : Selection P.R) (o : Ops)

variable {s o}

variable {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes P.tr} {G : Points}

theorem label_bound (L : Basis P.R z D) (hT : SeamTranslation D) (hMF : ManyFields D) (h : PointClauses s.S G o) (hr : ReflectionClauses s.S G o)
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
        (chain_bound L hT hMF hm hcells hM eM e0' (by linarith) (κ₁ := κ) rfl hκ w1 gβ' β0 (compact_shift gc _) (tsupport_shift _ ⟨x₀, hx₀⟩) b0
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


theorem board_bound (P : Programme) (E : Euclid P) :
  ∀ z D, Basis P.R z D → SeamTranslation D → AdjointIsReflection E D →
    PointFunctions P E → Translations P E → ReflectionPositivity P E → ManyFields D →
    ∀ s, OperatorBound s.S (E.o s) := by
  intro z D L hT hA hP hTr hRf hMF s V
  have key : ∀ V ∈ Submodule.span ℂ D.G, OB s (E.o s) V := fun V hV => by
    induction hV using Submodule.span_induction with
    | mem V hV => exact label_bound L hT hMF (hP s) (hRf s) (hTr s) (hA s) hV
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

end FixedWords

#print axioms FixedWords.label_bound
#print axioms FixedWords.board_bound
