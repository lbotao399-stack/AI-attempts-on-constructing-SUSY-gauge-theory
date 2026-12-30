import Recon.Stmt.Kernel

/-! # The leaf `RegularKernel` from its nodes -/

noncomputable section

open scoped SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi Function
open LatticeDag LatticeDag.FieldNodes LatticeDag.Xi LatticeDag.Ring LatticeDag.RingSplit

namespace Recon.Regular

theorem regularKernel_of (num : NumberKernel) (reg : RegularCoeff) (all : CloseAll) (grow : GrowthPass) (words : WordsPass) (en : EnergyPass) : RegularKernel := by
  intro T K ω b cl rep _ n m o ⟨δ, weight, δ0, h⟩
  obtain ⟨c, c1, c2, c3⟩ := num T K ω cl rep
  obtain ⟨ρ, D, ρ0, D1, D2, D3, D4⟩ := reg T K ω b cl rep n m o
  obtain ⟨w', E⟩ := en T b o weight
  choose r D' r0 h using h
  let r₀ (κ : ℝ) : ℝ := min (r κ) (ρ / (2 * (|κ| + 1)))
  have rp (κ) : 0 < r₀ κ := lt_min (r0 κ) (by positivity)
  have kr (κ) : κ * r₀ κ < ρ := by
    have a : κ * r₀ κ ≤ (|κ| + 1) * (ρ / (2 * (|κ| + 1))) :=
      mul_le_mul ((le_abs_self κ).trans (by linarith)) (min_le_right _ _) (rp κ).le (by positivity)
    have e : (|κ| + 1) * (ρ / (2 * (|κ| + 1))) = ρ / 2 := by field_simp; ring
    linarith
  have sub (κ) : Shape κ (r₀ κ) ⊆ Shape κ (r κ) := fun p hp => ⟨hp.1, hp.2.1.trans (min_le_left _ _), hp.2.2⟩
  have nr (κ) : Shape κ (r₀ κ) ⊆ Near ρ := by
    intro p hp
    have d : 0 < dist p.1 p.2 := dist_pos.2 hp.1
    have q : (|κ| + 1) * r₀ κ < ρ := by
      have a : (|κ| + 1) * r₀ κ ≤ (|κ| + 1) * (ρ / (2 * (|κ| + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      have e : (|κ| + 1) * (ρ / (2 * (|κ| + 1))) = ρ / 2 := by field_simp; ring
      linarith
    have b : κ * dist p.1 p.2 ≤ (|κ| + 1) * r₀ κ :=
      mul_le_mul ((le_abs_self κ).trans (by linarith)) hp.2.1 d.le (by positivity)
    exact ⟨hp.1, (hp.2.2.1.trans b).trans_lt q, (hp.2.2.2.trans b).trans_lt q⟩
  have g' (κ V) (hV : V ∈ T.dim n) (W) (hW : W ∈ T.dim m) : Growth T ω κ (r₀ κ) (D' κ) V W := by
    obtain ⟨-, ⟨C, N, h1⟩, h2, -⟩ := h κ V hV W hW
    exact ⟨⟨C, N, fun x y hx => h1 x y (sub κ hx)⟩, fun ℓ => by
      obtain ⟨C, N, h2⟩ := h2 ℓ; exact ⟨C, N, fun x y hx => h2 x y (sub κ hx)⟩⟩
  have cls (κ V) (hV : V ∈ T.dim n) (W) (hW : W ∈ T.dim m) : Close T δ κ (r₀ κ) D (D' κ) V W :=
    all T ω δ κ _ ρ D _ V W δ0 (rp κ) ρ0 (kr κ) (D2 V hV W hW) (g' κ V hV W hW)
      (D4 κ δ (D' κ) δ0 V hV W hW (h κ V hV W hW).1 (h κ V hV W hW).2.2.2.1)
  have mem (κ V) (hV : V ∈ T.dim n) (W) (hW : W ∈ T.dim m) (x y) : D x y V W ∈ T.dim o ∧ D' κ x y V W ∈ T.dim o :=
    ⟨D1 x y V hV W hW, (h κ V hV W hW).1 x y⟩
  refine ⟨⟨o, c, D, D1, r₀, rp, fun κ V hV W hW ℓ => ?_, fun κ V hV W hW ℓ => ⟨(c2 V W).mono fun p hp => hp.1, (D2 V hV W hW ℓ).mono (nr κ)⟩,
    fun A B hA hB x y x' y' hx hy V hV W hW => ⟨c3 A B hA hB x y x' y' hx hy V W, D3 A B hA hB x y x' y' hx hy V hV W hW⟩⟩, rfl, ?_, ?_⟩
  · obtain ⟨⟨C, N, h1⟩, h2⟩ := grow T ω δ κ _ D _ V W δ0 (rp κ) (g' κ V hV W hW) (cls κ V hV W hW)
    obtain ⟨C', N', h2⟩ := h2 ℓ
    let M := max N N'
    let R := max 1 (r₀ κ)
    have key {a C : ℝ} {N : ℕ} (hN : N ≤ M) {d : ℝ} (d0 : 0 < d) (dR : d ≤ R) (h : a ≤ C / d ^ N) : a ≤ (|C| * R ^ M) / d ^ M := by
      refine h.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have R1 : (1 : ℝ) ≤ R := le_max_left _ _
      have p : d ^ M ≤ R ^ M * d ^ N := by
        rw [← Nat.sub_add_cancel hN, pow_add]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact (pow_le_pow_left₀ d0.le dR _).trans (pow_le_pow_right₀ R1 (by omega))
      calc C * d ^ M ≤ |C| * d ^ M := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
        _ ≤ |C| * (R ^ M * d ^ N) := mul_le_mul_of_nonneg_left p (abs_nonneg _)
        _ = _ := by ring
    refine ⟨max (|C| * R ^ M) (|C'| * R ^ M), M, fun x y hx => ?_⟩
    have d0 : 0 < dist x y := dist_pos.2 hx.1
    have dR : dist x y ≤ R := hx.2.1.trans (le_max_right _ _)
    exact ⟨(key (le_max_left _ _) d0 dR (h1 x y hx _ (c1 V W x y hx.1))).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)),
      (key (le_max_right _ _) d0 dR (h2 x y hx)).trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))⟩
  · exact ⟨δ, δ0, fun V hV W hW κ l h1 h2 => words T K ω b cl rep o δ κ _ D _ V W δ0 (rp κ) (mem κ V hV W hW) (cls κ V hV W hW)
      (h κ V hV W hW).2.2.2.1 (fun x y => c x y V W) (c1 V W) l h1 h2⟩
  · refine ⟨w', δ, r₀, δ0, rp, fun κ V hV W hW => ?_⟩
    obtain ⟨C, hC⟩ := (h κ V hV W hW).2.2.2.2
    obtain ⟨C, hC⟩ := E ω δ κ _ D _ V W δ0 (rp κ) (mem κ V hV W hW) (cls κ V hV W hW) ⟨C, fun x y hx => hC x y (sub κ hx)⟩
    exact ⟨C, fun x y hx x0 y0 B b hB hb => hC x y hx x0 y0 B b _ hB hb (c1 V W x y hx.1)⟩

theorem exists_below {N : ℕ} (r : Fin N → ℝ) (h : ∀ j, 0 < r j) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ j, ρ ≤ r j := by
  have p : 0 ≤ ∑ j, (r j)⁻¹ := Finset.sum_nonneg fun j _ => (inv_pos.2 (h j)).le
  refine ⟨(1 + ∑ j, (r j)⁻¹)⁻¹, by positivity, fun j => inv_le_of_inv_le₀ (h j) ?_⟩
  exact (Finset.single_le_sum (fun j _ => (inv_pos.2 (h j)).le) (Finset.mem_univ j)).trans (by linarith)

theorem near_mono {r s : ℝ} (h : r ≤ s) : Near r ⊆ Near s := fun _ hp => ⟨hp.1, hp.2.1.trans_le h, hp.2.2.trans_le h⟩

theorem near_open (ρ : ℝ) : IsOpen (Near ρ) :=
  (isOpen_ne_fun continuous_fst continuous_snd).inter
    ((isOpen_lt continuous_fst.norm continuous_const).inter (isOpen_lt continuous_snd.norm continuous_const))

theorem phi_int (mean : MeanContinuous) (cont : PhiContinuous) {T : Theory} (b : NeutralExp.Base T) {N : ℕ} {S : Fin N → Num T} {d : Fin N
  → T.L} {ρ : ℝ}
    (hS : ∀ j V W, ContinuousOn (fun p : E4 × E4 => S j p.1 p.2 V W) (Near ρ)) :
    PhiInt T S d ρ ∧ ∀ ℓ V W, ContinuousOn (fun p => UnitaryMean.m (phi T S d ρ ℓ V W p)) (Near ρ) := by
  haveI : LocallyCompactSpace (Near ρ) := (near_open ρ).locallyCompactSpace
  have key (ℓ V W) := mean (Near ρ) (fun p => phi T S d ρ ℓ V W p) (by
    refine (cont T b N S d ρ hS ℓ V W).comp (f := fun q : Near ρ × (SL2 × SL2) => ((q.1 : E4 × E4), q.2)) (by fun_prop) ?_
    exact fun q hq => ⟨q.1.2, hq⟩)
  refine ⟨fun ℓ V W p => ?_, fun ℓ V W => continuousOn_iff_continuous_restrict.2 (key ℓ V W).2⟩
  by_cases hp : p ∈ Near ρ
  · exact (key ℓ V W).1 ⟨p, hp⟩
  · simp only [phi, if_neg hp]; exact integrable_zero _ _ _

theorem regularCoeff_of (sep : SeparatingWords) (mean : MeanContinuous) (sig : SignalExists) (cont : PhiContinuous) (lin : MeanLinear)
    (cov : MeanCovariant) (turn : TurnedClose) (close : MeanClose) : RegularCoeff := by
  intro T K ω b cl rep n m o
  obtain ⟨N, l, d, a, h1, h2, h3⟩ := sep T K ω b cl rep o
  choose r r0 S hS using fun j => sig T K ω cl rep (l j) (h1 j).1 (h1 j).2.1
  obtain ⟨ρ, ρ0, hρ⟩ := exists_below r r0
  have hS' (j) : IsSignal T ω (l j) ρ (S j) :=
    ⟨fun x y h => (hS j).1 x y (near_mono (hρ j) h), fun V W => ((hS j).2 V W).mono (near_mono (hρ j))⟩
  obtain ⟨int, ct⟩ := phi_int mean cont b (S := S) (d := d) fun j => (hS' j).2
  obtain ⟨D, D1, D2⟩ := lin T b N S d ρ o (fun j => (h1 j).2.2) int
  refine ⟨ρ, D, ρ0, fun x y V _ W _ => D1 x y V W, fun V _ W _ ℓ => ?_, fun A B hA hB x y x' y' hx hy V _ W _ =>
    cov T N S d ρ D D2 A B hA hB x y x' y' hx hy V W, fun κ δ D' _ V _ W _ mem hw ℓ => ?_⟩
  · exact (ct ℓ V W).congr fun p _ => D2 p.1 p.2 V W ℓ
  · exact close T b N S d a ρ o h3 int D D2 κ δ D' V W mem
      (fun j => turn T K ω cl rep (l j) (h1 j).1 (h1 j).2.1 (a j) (h2 j) ρ (S j) ρ0 (hS' j) κ δ D' V W hw) ℓ

end Recon.Regular
#print axioms Recon.Regular.regularCoeff_of
#print axioms Recon.Regular.regularKernel_of
