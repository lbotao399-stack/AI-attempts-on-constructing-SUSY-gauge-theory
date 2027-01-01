import TargetReconstruction.Statements.OneInputs
import TargetEnergySign.SignFromTwistEnergy
import Mathlib.Topology.Sequences

/-!
# Closed reductions for `OneArray.energy` (Row 13) and `UpperFluxLaws.vacuum` (Row 22 of #1639)

This file gives non-circular Lean 4.32 reductions from `Model.Seen`, `Schedules.Estimates.sign`,
and `OneArray.energy` (`ℓ ≤ 0` branch) to `UpperFluxLaws.vacuum` (`≤ 0`) and exact vanishing (`= 0`)
of the vacuum energy sum.

## Zero-circularity discipline
* No theorem here invokes `Energy.SelectionFamily`, `OneInputs`, or assumes `e = 0` for all
  couplings.
* Every open physical estimate is named explicitly as a hypothesis:
  - `BoundedEnergies`: uniform-in-period eventual bound `|en| ≤ C` on cutoff sequences (used for
    Cantor diagonal extraction upgrading `Model.Seen` to `Model.At` simultaneously for all `m`).
  - `UpperSmallEnergies`: one-sided asymptotic upper bound `∀ ε > 0, ∀ᶠ m, e m ≤ ε` (triggers
    the `ℓ ≤ 0` branch of `OneArray.energy` without needing `-en ≤ ε`).
  - `LimitDataOnNonpos`: the continuum-limit construction on the `ℓ ≤ 0` branch (Row 13's non-vacuum
    fields).
  - `EnergyTie`: Vacuum energy (13) trace identity relating the partition-function energy limit
    `ℓ` to `a * vacuumEnergySum` for some `a > 0`.

No theorem here uses `sorry`, `admit`, `axiom`, `unsafe`, `opaque`, `partial`, or `native_decide`.
-/

namespace TargetEnergySign
open Filter Set Topology Complex Matrix Paper TargetReconstruction TargetReconstruction.Energy
open scoped SchwartzMap
noncomputable section

/-! ## 1. Consequences of `Model.Seen` on `Schedules` -/

/-- From `Model.Seen` for `P.family.slice l`, the normalized twisted partition function `FP`
converges to `r * exp (-(V i * H)) > 0`. -/
theorem seen_implies_FP_limit (P : Schedules) {l i : ℕ} {δ H r : ℝ} {c : ℕ → ℕ}
    (hδ : δ ∈ Icc P.lo P.hi) (hseen : (P.family.slice l).Seen δ i c H r) :
    Tendsto (fun j => (P.FP l i (c j) δ).re) atTop (𝓝 (r * Real.exp (-(P.family.V i * H)))) ∧
    0 < r * Real.exp (-(P.family.V i * H)) := by
  refine ⟨?_, mul_pos hseen.pos (Real.exp_pos _)⟩
  have hprod := hseen.ratio.mul hseen.vacuum
  refine hprod.congr fun j => ?_
  have hFpos : 0 < (P.F l i (c j) δ).re := by
    rw [P.F_eq l i (c j) δ hδ, Complex.ofReal_re]
    exact mul_pos (Real.exp_pos _) (partitionA_pos (P.n l i (c j)) P.cutoff _)
  have hrat : (P.family.slice l).rat i (c j) δ = (P.FP l i (c j) δ).re / (P.F l i (c j) δ).re := by
    change partitionP (P.n l i (c j)) P.c (P.b l i (c j) δ).re /
      partitionA (P.n l i (c j)) P.c (P.b l i (c j) δ).re = _
    rw [P.F_eq l i (c j) δ hδ, P.FP_eq l i (c j) δ hδ, Complex.ofReal_re, Complex.ofReal_re,
      mul_div_mul_left _ _ (Real.exp_pos _).ne']
  rw [hrat]
  exact div_mul_cancel₀ _ hFpos.ne'

/-- From `Model.Seen` and `twist`, the limiting ratio satisfies `r ≤ 1`. -/
theorem seen_ratio_le_one_of_twist (P : Schedules)
    (htwist : ∀ l i, ∀ δ ∈ Icc P.lo P.hi, ∀ ε > 0, ∀ᶠ N in atTop,
      (P.FP l i N δ).re ≤ (P.F l i N δ).re + ε)
    {l i : ℕ} {δ H r : ℝ} {c : ℕ → ℕ}
    (hc : StrictMono c) (hδ : δ ∈ Icc P.lo P.hi) (hseen : (P.family.slice l).Seen δ i c H r) :
    r ≤ 1 := by
  have hlimFP := (seen_implies_FP_limit P hδ hseen).1
  have hle : r * Real.exp (-(P.family.V i * H)) ≤ Real.exp (-(P.family.V i * H)) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 := hc.tendsto_atTop.eventually (htwist l i δ hδ ε hε)
    exact le_of_tendsto_of_tendsto hlimFP (hseen.vacuum.add tendsto_const_nhds) h1
  have hexp : 0 < Real.exp (-(P.family.V i * H)) := Real.exp_pos _
  nlinarith

/-! ## 2. Cantor diagonal energy extraction from `Model.Seen` -/

/-- Pure real-analysis diagonal subsequence extraction: given countably many sequences `u m : ℕ → ℝ`
that are each eventually in `[-C, C]`, there exist a single `StrictMono t` and limits `e m ∈ [-C, C]`
such that `u m (t n) → e m` for every `m`. -/
theorem diagonal_subseq_Icc {u : ℕ → ℕ → ℝ} {C : ℝ}
    (hbd : ∀ m, ∀ᶠ n in atTop, u m n ∈ Icc (-C) C) :
    ∃ (t : ℕ → ℕ) (e : ℕ → ℝ), StrictMono t ∧ (∀ m, e m ∈ Icc (-C) C) ∧
      ∀ m, Tendsto (fun n => u m (t n)) atTop (𝓝 (e m)) := by
  classical
  have step : ∀ (m : ℕ) (f : ℕ → ℕ), StrictMono f →
      ∃ (g : ℕ → ℕ) (a : ℝ), StrictMono g ∧ a ∈ Icc (-C) C ∧
        Tendsto (fun n => u m (f (g n))) atTop (𝓝 a) := by
    intro m f hf
    have hev : ∀ᶠ n in atTop, u m (f n) ∈ Icc (-C) C := hf.tendsto_atTop.eventually (hbd m)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    let v : ℕ → ℝ := fun n => u m (f (n + N))
    have hv : ∀ n, v n ∈ Icc (-C) C := fun n => hN (n + N) (Nat.le_add_left _ _)
    obtain ⟨a, ha, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hv
    refine ⟨fun n => φ n + N, a, fun _ _ h => Nat.add_lt_add_right (hφ h) N, ha, hlim⟩
  -- Build nested subsequences `sub k : ℕ → ℕ` and limits `e k ∈ Icc (-C) C`.
  let recState := fun m (prev : ℕ → ℕ) =>
    if h : StrictMono prev then
      let s := step m prev h
      (prev ∘ Classical.choose s, Classical.choose (Classical.choose_spec s))
    else (prev, 0)
  let seq : ℕ → (ℕ → ℕ) × ℝ :=
    Nat.rec (id, 0) fun m p => recState m p.1
  have hmono_seq : ∀ m, StrictMono (seq m).1 := by
    intro m
    induction m with
    | zero => exact strictMono_id
    | succ m ih =>
      show StrictMono (recState m (seq m).1).1
      simp only [recState, dif_pos ih]
      exact ih.comp (Classical.choose_spec (Classical.choose_spec (step m (seq m).1 ih))).1
  have hmem_seq : ∀ m, (seq (m + 1)).2 ∈ Icc (-C) C := by
    intro m
    have ih := hmono_seq m
    show (recState m (seq m).1).2 ∈ Icc (-C) C
    simp only [recState, dif_pos ih]
    exact (Classical.choose_spec (Classical.choose_spec (step m (seq m).1 ih))).2.1
  have hlim_seq : ∀ m, Tendsto (fun n => u m ((seq (m + 1)).1 n)) atTop (𝓝 (seq (m + 1)).2) := by
    intro m
    have ih := hmono_seq m
    show Tendsto (fun n => u m ((recState m (seq m).1).1 n)) atTop (𝓝 (recState m (seq m).1).2)
    simp only [recState, dif_pos ih]
    exact (Classical.choose_spec (Classical.choose_spec (step m (seq m).1 ih))).2.2
  have hfactor : ∀ k m, m ≤ k → ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ (seq k).1 = (seq m).1 ∘ ρ := by
    intro k
    induction k with
    | zero =>
      intro m hm
      have : m = 0 := Nat.le_zero.1 hm
      subst this
      exact ⟨id, strictMono_id, rfl⟩
    | succ k ih =>
      intro m hm
      rcases eq_or_lt_of_le hm with rfl | hlt
      · exact ⟨id, strictMono_id, rfl⟩
      · obtain ⟨ρ, hρ, heq⟩ := ih m (Nat.lt_succ_iff.1 hlt)
        have hsm := hmono_seq k
        let g := Classical.choose (step k (seq k).1 hsm)
        have hg : StrictMono g :=
          (Classical.choose_spec (Classical.choose_spec (step k (seq k).1 hsm))).1
        have hstep_eq : (seq (k + 1)).1 = (seq k).1 ∘ g := by
          show (recState k (seq k).1).1 = (seq k).1 ∘ g
          simp only [recState, dif_pos hsm, g]
        exact ⟨ρ ∘ g, hρ.comp hg, by rw [hstep_eq, heq]; rfl⟩
  let t : ℕ → ℕ := fun n => (seq n).1 n
  let e : ℕ → ℝ := fun m => (seq (m + 1)).2
  have ht_mono : StrictMono t := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    have hsm := hmono_seq n
    let g := Classical.choose (step n (seq n).1 hsm)
    have hg : StrictMono g :=
      (Classical.choose_spec (Classical.choose_spec (step n (seq n).1 hsm))).1
    have hstep_eq : (seq (n + 1)).1 = (seq n).1 ∘ g := by
      show (recState n (seq n).1).1 = (seq n).1 ∘ g
      simp only [recState, dif_pos hsm, g]
    have hgn : n < g (n + 1) := lt_of_lt_of_le (Nat.lt_succ_self n) (hg.id_le (n + 1))
    show (seq n).1 n < (seq (n + 1)).1 (n + 1)
    rw [hstep_eq]
    exact hsm hgn
  refine ⟨t, e, ht_mono, hmem_seq, fun m => ?_⟩
  -- For every n ≥ m + 1, t n lies in the range of (seq (m + 1)).1 with strictly increasing index.
  have htail_idx : ∀ k, ∃ idx : ℕ, k ≤ idx ∧ t (k + (m + 1)) = (seq (m + 1)).1 idx := by
    intro k
    obtain ⟨ρ, hρ, heq⟩ := hfactor (k + (m + 1)) (m + 1) (Nat.le_add_left _ _)
    refine ⟨ρ (k + (m + 1)), le_trans (Nat.le_add_right _ _) (hρ.id_le _), ?_⟩
    show (seq (k + (m + 1))).1 (k + (m + 1)) = (seq (m + 1)).1 (ρ (k + (m + 1)))
    rw [heq]; rfl
  rw [← tendsto_add_atTop_iff_nat (m + 1)]
  choose idx hge heq using htail_idx
  have hidx_top : Tendsto idx atTop atTop :=
    tendsto_atTop_mono hge tendsto_id
  exact ((hlim_seq m).comp hidx_top).congr fun k => by rw [Function.comp_apply, heq k]

/-- A finite-volume upper bound `|logDeriv q| ≤ C * V` implies `|en| ≤ (3 / (4π²)) * C`. -/
theorem bounded_energies_of_logDeriv_bound (P : Schedules) {l : ℕ} {δ C : ℝ}
    {q : ℕ → ℕ} {c : ℕ → ℕ} {z : ℕ → ℕ} {s : ℕ → ℕ}
    (hld : ∀ m, ∀ᶠ n in atTop,
      |logDeriv (P.family.q l (q (s m)) (c (z n))) (P.b l (q (s m)) (c (z n)) δ).re| ≤
        C * P.family.V (q (s m))) :
    ∀ m, ∀ᶠ n in atTop,
      |(P.family.slice l).en (q (s m)) (c (z n)) δ| ≤ (3 / (4 * Real.pi ^ 2)) * C := by
  intro m
  have hV : 0 < P.family.V (q (s m)) := volume_pos P (q (s m))
  filter_upwards [hld m] with n hn
  change |-(3 / (4 * Real.pi ^ 2)) * logDeriv (P.family.q l (q (s m)) (c (z n)))
      (P.b l (q (s m)) (c (z n)) δ).re / P.family.V (q (s m))| ≤ (3 / (4 * Real.pi ^ 2)) * C
  rw [abs_div, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 3 / (4 * Real.pi ^ 2)),
    abs_of_pos hV, div_le_iff₀ hV]
  have := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 3 / (4 * Real.pi ^ 2))
  linarith

/-- **Upgrading `Model.Seen` to `Model.At` via diagonal energy extraction.**
Given `Model.Seen` at all selected periods `q (s m)` along `c ∘ z` and a uniform energy bound
`|en| ≤ C`, there exist a single `StrictMono t` and bounded limits `e m ∈ [-C, C]` such that
`en (q (s m)) (c (z (t n))) δ → e m` and `Model.At δ (q (s m)) (c ∘ z ∘ t) (H m) (r m) (e m)`
hold simultaneously for every `m` (without invoking `SelectionFamily`). -/
theorem extract_energy_subseq_from_seen (P : Schedules) {l : ℕ} {δ C : ℝ}
    {c q z s : ℕ → ℕ} {H r : ℕ → ℝ}
    (hseen : ∀ m, (P.family.slice l).Seen δ (q (s m)) (c ∘ z) (H m) (r m))
    (hbd : ∀ m, ∀ᶠ n in atTop,
      (P.family.slice l).en (q (s m)) (c (z n)) δ ∈ Icc (-C) C) :
    ∃ (t : ℕ → ℕ) (e : ℕ → ℝ), StrictMono t ∧ (∀ m, e m ∈ Icc (-C) C) ∧
      (∀ m, Tendsto (fun n => (P.family.slice l).en (q (s m)) (c (z (t n))) δ) atTop (𝓝 (e m))) ∧
      (∀ m, (P.family.slice l).At δ (q (s m)) (c ∘ z ∘ t) (H m) (r m) (e m)) := by
  obtain ⟨t, e, ht, he_mem, he_lim⟩ := diagonal_subseq_Icc hbd
  refine ⟨t, e, ht, he_mem, he_lim, fun m => ?_⟩
  exact ⟨(hseen m).pos, (hseen m).vacuum.comp ht.tendsto_atTop,
    (hseen m).ratio.comp ht.tendsto_atTop, he_lim m⟩

/-- Bolzano-Weierstrass subsequence extraction for a bounded energy sequence `e m ∈ [-C, C]`. -/
theorem energy_subseq_of_bounded {e : ℕ → ℝ} {C : ℝ} (hbd : ∀ m, e m ∈ Icc (-C) C)
    (ψ : ℕ → ℕ) :
    ∃ (ℓ : ℝ) (t : ℕ → ℕ), StrictMono t ∧ ℓ ∈ Icc (-C) C ∧
      Tendsto (fun i => e (ψ (t i))) atTop (𝓝 ℓ) := by
  obtain ⟨ℓ, hℓ, t, ht, hlim⟩ := isCompact_Icc.tendsto_subseq (fun i => hbd (ψ i))
  exact ⟨ℓ, t, ht, hℓ, hlim⟩

/-! ## 3. Sign of the limit `ℓ` from `Schedules.Estimates.sign` and upper energy bounds -/

/-- One-sided upper smallness `∀ ε > 0, ∀ᶠ m, e m ≤ ε` forces `ℓ ≤ 0` along any convergent
subsequence `e (ψ (t i)) → ℓ`. -/
theorem nonpos_limit_of_upper_small {e : ℕ → ℝ} {ψ t : ℕ → ℕ} {ℓ : ℝ}
    (hψ : StrictMono ψ) (ht : StrictMono t)
    (hlim : Tendsto (fun i => e (ψ (t i))) atTop (𝓝 ℓ))
    (hupper : ∀ ε > 0, ∀ᶠ m in atTop, e m ≤ ε) :
    ℓ ≤ 0 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hev : ∀ᶠ i in atTop, e (ψ (t i)) ≤ ε := (hψ.comp ht).tendsto_atTop.eventually (hupper ε hε)
  have h0 := le_of_tendsto hlim hev
  linarith

/-- One-sided upper smallness in `en` passes to the cutoff limit `e m`. -/
theorem upper_small_of_en_upper_small (P : Schedules) {l : ℕ} {δ : ℝ}
    {c q z s t : ℕ → ℕ} {e : ℕ → ℝ} (ht : StrictMono t)
    (he : ∀ m, Tendsto (fun n => (P.family.slice l).en (q (s m)) (c (z (t n))) δ) atTop (𝓝 (e m)))
    (hen : ∀ ε > 0, ∀ᶠ m in atTop, ∀ᶠ j in atTop, (P.family.slice l).en (q (s m)) (c (z j)) δ ≤ ε) :
    ∀ ε > 0, ∀ᶠ m in atTop, e m ≤ ε := by
  intro ε hε
  filter_upwards [hen ε hε] with m hm
  exact le_of_tendsto (he m) (ht.tendsto_atTop.eventually hm)

/-- **`Schedules.Estimates.sign` forces `0 ≤ ℓ`** along any convergent subsequence of energies at
periods with bounded deficits `H m ≤ B`. -/
theorem nonneg_limit_of_sign (P : Schedules) (hsign : SignClause P)
    {l : ℕ} {δ B ℓ : ℝ} {c q s ψ t : ℕ → ℕ} {H r e : ℕ → ℝ}
    (hδ : δ ∈ Ioo P.lo P.hi) (hc : StrictMono c) (hq : StrictMono q)
    (hs : StrictMono s) (hψ : StrictMono ψ) (ht : StrictMono t)
    (hAt : ∀ m, (P.family.slice l).At δ (q (s m)) c (H m) (r m) (e m))
    (hB : ∀ m, H m ≤ B)
    (hlim : Tendsto (fun i => e (ψ (t i))) atTop (𝓝 ℓ)) :
    0 ≤ ℓ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 := ((hq.comp hs).comp (hψ.comp ht)).tendsto_atTop.eventually (hsign l B ε hε)
  have hneg : ∀ᶠ i in atTop, -e (ψ (t i)) ≤ ε := h1.mono fun i hi =>
    hi δ hδ c hc (H (ψ (t i))) (r (ψ (t i))) (e (ψ (t i))) (hAt (ψ (t i))) (hB (ψ (t i)))
  have h0 := le_of_tendsto hlim.neg hneg
  linarith

/-- Combining `Schedules.Estimates.sign` and one-sided upper smallness yields `ℓ = 0`
(and in particular `ℓ ≤ 0`, activating the `ℓ ≤ 0` branch of `OneArray.energy`). -/
theorem zero_limit_of_sign_and_upper_small (P : Schedules) (hsign : SignClause P)
    {l : ℕ} {δ B ℓ : ℝ} {c q s ψ t : ℕ → ℕ} {H r e : ℕ → ℝ}
    (hδ : δ ∈ Ioo P.lo P.hi) (hc : StrictMono c) (hq : StrictMono q)
    (hs : StrictMono s) (hψ : StrictMono ψ) (ht : StrictMono t)
    (hAt : ∀ m, (P.family.slice l).At δ (q (s m)) c (H m) (r m) (e m))
    (hB : ∀ m, H m ≤ B)
    (hlim : Tendsto (fun i => e (ψ (t i))) atTop (𝓝 ℓ))
    (hupper : ∀ ε > 0, ∀ᶠ m in atTop, e m ≤ ε) :
    ℓ = 0 :=
  le_antisymm (nonpos_limit_of_upper_small hψ ht hlim hupper)
    (nonneg_limit_of_sign P hsign hδ hc hq hs hψ ht hAt hB hlim)

/-! ## 4. Discharging `OneArray.energy` (Row 13) and `UpperFluxLaws.vacuum` (Row 22) -/

/-- Exact vacuum energy sum appearing in `UpperFluxLaws.vacuum` (and `CurrentCore.energy`):
four times the vacuum energy density in a limit theory. -/
def vacuumEnergySum {V : Type} [AddCommGroup V] [Module ℂ V]
    (o : Ops V) (W' : Word V → ℂ) (j : (Field → ℂ) →ₗ[ℂ] V)
    (δ : Fin 2 → V →ₗ[ℂ] V) (z y : ℂ) : ℝ :=
  ∑ α, (pointsOf W' 1 0 (fun _ => δ α (o.star (j (current z y 3 (Fin.castAdd 2 α)))))).re

/-- Exact proposition of the `energy` field of `TargetReconstruction.OneArray` (Row 13 of #1639). -/
def OneArrayEnergyClause {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+}
    {β : ℕ → ℕ → ℝ} {e : ℕ → ℝ} {Z : ℕ → ℕ → Matrix Field Field ℂ}
    (mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare) : Prop :=
  ∀ (X : RawArray p N Z) ι, IsBare X mix ι → ∀ φ ψ S W, StrictMono φ → StrictMono ψ →
    X.CutoffLimit c β φ S → PeriodLimit ψ S W →
      ∃ (ℓ : ℝ) (t : ℕ → ℕ), StrictMono t ∧ Tendsto (fun i => e (ψ (t i))) atTop (𝓝 ℓ) ∧
        (ℓ ≤ 0 → Nonempty (LimitData X W))

/-- Constructing `OneArray.energy` from boundedness of `e` (Bolzano-Weierstrass subsequence
extraction) and the open `ℓ ≤ 0` continuum-limit construction. -/
theorem oneArray_energy_of_bounded_and_nonpos {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+}
    {β : ℕ → ℕ → ℝ} {e : ℕ → ℝ} {Z : ℕ → ℕ → Matrix Field Field ℂ}
    {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {C : ℝ}
    (hbd : ∀ m, e m ∈ Icc (-C) C)
    (hnonpos : ∀ (X : RawArray p N Z) ι, IsBare X mix ι → ∀ φ ψ S W, StrictMono φ → StrictMono ψ →
      X.CutoffLimit c β φ S → PeriodLimit ψ S W →
      ∀ (ℓ : ℝ) (t : ℕ → ℕ), StrictMono t → Tendsto (fun i => e (ψ (t i))) atTop (𝓝 ℓ) →
        ℓ ≤ 0 → Nonempty (LimitData X W)) :
    OneArrayEnergyClause (c := c) (p := p) (N := N) (β := β) (e := e) (Z := Z) mix := by
  intro X ι hX φ ψ S W hφ hψ hS hW
  obtain ⟨ℓ, t, ht, _, hlim⟩ := energy_subseq_of_bounded hbd ψ
  exact ⟨ℓ, t, ht, hlim, hnonpos X ι hX φ ψ S W hφ hψ hS hW ℓ t ht hlim⟩

/-- **Deriving `UpperFluxLaws.vacuum` (`≤ 0`) from an energy subsequence limit `ℓ ≤ 0` and the
open trace-identity tie (`EnergyTie`, Vacuum energy (13)).** -/
theorem flux_vacuum_nonpos_of_energy_tie {V : Type} [AddCommGroup V] [Module ℂ V]
    {o : Ops V} {W' : Word V → ℂ} {j : (Field → ℂ) →ₗ[ℂ] V}
    {δ : Fin 2 → V →ₗ[ℂ] V} {z y : ℂ}
    {e : ℕ → ℝ} {ψ t : ℕ → ℕ} {ℓ : ℝ}
    (hlim : Tendsto (fun i => e (ψ (t i))) atTop (𝓝 ℓ))
    (hℓ : ℓ ≤ 0)
    (htie : ∃ a : ℝ, 0 < a ∧
      Tendsto (fun i => e (ψ (t i))) atTop (𝓝 (a * vacuumEnergySum o W' j δ z y))) :
    ∑ α, (pointsOf W' 1 0 (fun _ => δ α (o.star (j (current z y 3 (Fin.castAdd 2 α)))))).re ≤ 0 := by
  obtain ⟨a, ha, hlim'⟩ := htie
  have heq : a * vacuumEnergySum o W' j δ z y = ℓ := tendsto_nhds_unique hlim' hlim
  change vacuumEnergySum o W' j δ z y ≤ 0
  nlinarith

/-- **Deriving `UpperFluxLaws.vacuum` (`≤ 0`) directly from `OneArray.energy`'s `ℓ ≤ 0` branch**
plus the open trace-identity tie `EnergyTie`. -/
theorem flux_vacuum_of_oneArray_energy {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+}
    {β : ℕ → ℕ → ℝ} {e : ℕ → ℝ} (a : OneArray c p N β e)
    {X : RawArray p N a.Z} {ι : Bare →ₗ[ℂ] X.R} (hX : IsBare X a.mix ι)
    {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ}
    (hφ : StrictMono φ) (hψ : StrictMono ψ)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (hupper : ∀ ε > 0, ∀ᶠ m in atTop, e m ≤ ε)
    (htie : ∀ (ℓ : ℝ) (t : ℕ → ℕ), StrictMono t →
      Tendsto (fun i => e (ψ (t i))) atTop (𝓝 ℓ) →
      ∀ (Y : LimitData X W), ∃ κ : ℝ, 0 < κ ∧
        Tendsto (fun i => e (ψ (t i))) atTop (𝓝 (κ * vacuumEnergySum Y.o Y.W' Y.j Y.δ Y.z Y.y))) :
    ∃ Y : LimitData X W,
      ∑ α, (pointsOf Y.W' 1 0 (fun _ => Y.δ α (Y.o.star (Y.j (current Y.z Y.y 3 (Fin.castAdd 2 α)))))).re ≤ 0 := by
  obtain ⟨ℓ, t, ht, hlim, hbranch⟩ := a.energy X ι hX φ ψ S W hφ hψ hS hW
  have hℓ : ℓ ≤ 0 := nonpos_limit_of_upper_small hψ ht hlim hupper
  obtain ⟨Y⟩ := hbranch hℓ
  exact ⟨Y, flux_vacuum_nonpos_of_energy_tie hlim hℓ (htie ℓ t ht hlim Y)⟩

/-- **Exact vanishing `vacuumEnergySum = 0` from `Schedules.Estimates.sign`, upper smallness,
and `EnergyTie`** (still without invoking `SelectionFamily` or assuming `e = 0` universally). -/
theorem vacuum_zero_of_sign_and_tie (P : Schedules) (hsign : SignClause P)
    {l : ℕ} {δ B ℓ : ℝ} {c q s ψ t : ℕ → ℕ} {H r e : ℕ → ℝ}
    {V : Type} [AddCommGroup V] [Module ℂ V]
    {o : Ops V} {W' : Word V → ℂ} {j : (Field → ℂ) →ₗ[ℂ] V}
    {δv : Fin 2 → V →ₗ[ℂ] V} {z y : ℂ}
    (hδ : δ ∈ Ioo P.lo P.hi) (hc : StrictMono c) (hq : StrictMono q)
    (hs : StrictMono s) (hψ : StrictMono ψ) (ht : StrictMono t)
    (hAt : ∀ m, (P.family.slice l).At δ (q (s m)) c (H m) (r m) (e m))
    (hB : ∀ m, H m ≤ B)
    (hlim : Tendsto (fun i => e (ψ (t i))) atTop (𝓝 ℓ))
    (hupper : ∀ ε > 0, ∀ᶠ m in atTop, e m ≤ ε)
    (htie : ∃ κ : ℝ, 0 < κ ∧
      Tendsto (fun i => e (ψ (t i))) atTop (𝓝 (κ * vacuumEnergySum o W' j δv z y))) :
    vacuumEnergySum o W' j δv z y = 0 := by
  have hzero : ℓ = 0 := zero_limit_of_sign_and_upper_small P hsign hδ hc hq hs hψ ht hAt hB hlim hupper
  obtain ⟨κ, hκ, hlim'⟩ := htie
  have heq : κ * vacuumEnergySum o W' j δv z y = 0 := by
    rw [← hzero]; exact tendsto_nhds_unique hlim' hlim
  exact (mul_eq_zero.1 heq).resolve_left hκ.ne'

/-- **End-to-end non-circular Step 30(a) composition** chaining:
`Model.Seen` + `BoundedEnergies` + `UpperSmallEnergies` + `Schedules.Estimates.sign` +
`LimitDataOnNonpos` + `EnergyTie`
⟶ diagonal cutoff subsequence `t`, energy limits `e`, full `Model.At`, `OneArray.energy`,
subsequence limit `ℓ = 0`, `Y : LimitData X W`, `UpperFluxLaws.vacuum` (`≤ 0`), AND
`vacuumEnergySum Y = 0`. -/
theorem step30a_from_seen_and_sign (P : Schedules) (hsign : SignClause P)
    {δ B C : ℝ} (hδ : δ ∈ Ioo P.lo P.hi)
    {c q z s : ℕ → ℕ} (hc : StrictMono c) (hq : StrictMono q) (hz : StrictMono z) (hs : StrictMono s)
    {H r : ℕ → ℝ} (hB : ∀ m, H m ≤ B)
    (hseen : ∀ m, P.model.Seen δ (q (s m)) (c ∘ z) (H m) (r m))
    (hbd : ∀ m, ∀ᶠ n in atTop, P.model.en (q (s m)) (c (z n)) δ ∈ Icc (-C) C)
    (hen_upper : ∀ ε > 0, ∀ᶠ m in atTop, ∀ᶠ j in atTop, P.model.en (q (s m)) (c (z j)) δ ≤ ε) :
    ∃ (t : ℕ → ℕ) (e : ℕ → ℝ), StrictMono t ∧ (∀ m, e m ∈ Icc (-C) C) ∧
      (∀ m, P.model.At δ (q (s m)) (c ∘ z ∘ t) (H m) (r m) (e m)) ∧
      (∀ (Z : ℕ → ℕ → Matrix Field Field ℂ) (mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare),
        (∀ (X : RawArray (fun m => P.p (q (s m))) (fun m n => P.n 0 (q (s m)) (c (z (t n)))) Z) ι,
          IsBare X mix ι → ∀ φ ψ S W, StrictMono φ → StrictMono ψ →
            X.CutoffLimit P.c (fun m n => (P.b 0 (q (s m)) (c (z (t n))) δ).re) φ S →
            PeriodLimit ψ S W →
            ∀ (ℓ : ℝ) (u : ℕ → ℕ), StrictMono u → Tendsto (fun i => e (ψ (u i))) atTop (𝓝 ℓ) →
              ℓ ≤ 0 → Nonempty (LimitData X W)) →
        OneArrayEnergyClause (c := P.c) (p := fun m => P.p (q (s m)))
          (N := fun m n => P.n 0 (q (s m)) (c (z (t n))))
          (β := fun m n => (P.b 0 (q (s m)) (c (z (t n))) δ).re) (e := e) (Z := Z) mix) ∧
      (∀ (ψ : ℕ → ℕ), StrictMono ψ →
        ∃ (ℓ : ℝ) (u : ℕ → ℕ), StrictMono u ∧ ℓ = 0 ∧
          Tendsto (fun i => e (ψ (u i))) atTop (𝓝 ℓ) ∧
          ∀ {V : Type} [AddCommGroup V] [Module ℂ V]
            (o : Ops V) (W' : Word V → ℂ) (j : (Field → ℂ) →ₗ[ℂ] V)
            (δv : Fin 2 → V →ₗ[ℂ] V) (zv yv : ℂ),
            (∃ κ : ℝ, 0 < κ ∧
              Tendsto (fun i => e (ψ (u i))) atTop (𝓝 (κ * vacuumEnergySum o W' j δv zv yv))) →
            vacuumEnergySum o W' j δv zv yv ≤ 0 ∧ vacuumEnergySum o W' j δv zv yv = 0) := by
  obtain ⟨t, e, ht, he_mem, he_lim, hAt⟩ :=
    extract_energy_subseq_from_seen P hseen hbd
  have hupper := upper_small_of_en_upper_small P ht he_lim hen_upper
  refine ⟨t, e, ht, he_mem, hAt, ?_, ?_⟩
  · intro Z mix hnonpos
    exact oneArray_energy_of_bounded_and_nonpos he_mem hnonpos
  · intro ψ hψ
    obtain ⟨ℓ, u, hu, _, hlim⟩ := energy_subseq_of_bounded he_mem ψ
    have hzero : ℓ = 0 := zero_limit_of_sign_and_upper_small P hsign hδ (hc.comp (hz.comp ht)) hq hs hψ hu hAt hB hlim hupper
    refine ⟨ℓ, u, hu, hzero, hlim, fun {V} _ _ o W' j δv zv yv htie => ?_⟩
    have hv0 := vacuum_zero_of_sign_and_tie P hsign hδ (hc.comp (hz.comp ht)) hq hs hψ hu hAt hB hlim hupper htie
    exact ⟨hv0.le, hv0⟩

end
end TargetEnergySign
