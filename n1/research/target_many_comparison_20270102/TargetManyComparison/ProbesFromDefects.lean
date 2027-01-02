import TargetBareTransport.ProbeLimit
import TargetBareTransport.BareLimits
import TargetSourceMoments.BareBoundFromRecursion

/-!
# Row 10 (`TargetBareTransport.probes`) from finite-cutoff face-defect bounds

Closed, non-circular reductions of the 26 forward-face probes (`TargetBareTransport.probes`) from:

1. Direct single-insertion finite-cutoff face-defect bounds controlled by a spectator-word bound
   via `TargetBareTransport.bareBound` (or `TargetSourceMoments.BareWordRecursionData`).
2. A 3-term split at an approximate cutoff-level bare face field `g n : Bare` separating:
   * (i) the finite-cutoff face-defect error `(unit l, -g n)`,
   * (ii) the spectator-replacement difference on the bare slot `(0, g n - ref (faces (unit l)))`,
   * (iii) the pure-bare face-minus-reference `bareValue` vanishing along the cutoff sequence.
3. Subsequence-to-full-cutoff reduction via `TargetBareTransport.full_test` (under `X.Bounded`).
4. Composition with `TargetBareTransport.probes_iff`, `marked_iff`, `null_of_slots`, and
   `bounded_of_marked` to obtain `marked`, `NullReference`, and `RawArray.Bounded` for the
   alternating reference `ref.comp faces`.

No physical face-defect estimate is proved here. No circular use of `marked` or `probes` enters
any hypothesis.
-/

set_option autoImplicit false

namespace TargetManyComparison

open Filter Paper TargetReconstruction TargetBareTransport TargetLabelMotion TargetSourceMoments
open scoped Topology

universe u

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare}
  {X : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R}
  {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ} {ref : (Field → ℂ) →ₗ[ℂ] Bare}

/-! ## 1. Structural helpers: 26 probes, dropping the marked slot, and splitting the probe slot -/

/-- Confirm there are exactly 26 forward-face probes (`TargetLabelMotion.count`). -/
theorem card_probes_eq_26 : Fintype.card TargetLabelMotion.Index = 26 :=
  TargetLabelMotion.count

/-- Removing a single slot preserves torus separation `Separate d`. -/
theorem separate_drop_slot {V : Type} {d : ℝ} {u v : Word V} {e : V × Test}
    (h : Separate d (u ++ e :: v)) : Separate d (u ++ v) := by
  obtain ⟨ε, hε, hcomp, hpair⟩ := h
  refine ⟨ε, hε, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hu | hv
    · exact hcomp x (List.mem_append_left _ hu)
    · exact hcomp x (List.mem_append_right _ (List.mem_cons_of_mem _ hv))
  · rw [List.pairwise_append] at hpair ⊢
    rcases hpair with ⟨hu, hcv, hcross⟩
    rw [List.pairwise_cons] at hcv
    exact ⟨hu, hcv.2, fun a ha b hb => hcross a ha b (List.mem_cons_of_mem _ hb)⟩

/-- Exact finite-cutoff linearity identity splitting the marked probe slot `(unit l, -ref (faces (unit l)))`
at an intermediate bare face field `g : Bare`. -/
theorem probe_slot_split (h : IsBare X mix ι) (hc : IsCutoff c) (β : ℕ → ℕ → ℝ)
    (ref : (Field → ℂ) →ₗ[ℂ] Bare) {m : ℕ} (n : ℕ) (l : TargetLabelMotion.Index)
    (u v : Word Input) (f : Test) (g : Bare)
    (sep : Separate (p m) (u ++ ((unit l, -ref (faces (unit l))), f) :: v)) :
    physical (p m) (β m n) c (N m n) (Z m n) (mix m n)
        (u ++ ((unit l, -ref (faces (unit l))), f) :: v) =
      physical (p m) (β m n) c (N m n) (Z m n) (mix m n)
          (u ++ ((unit l, -g), f) :: v) +
        physical (p m) (β m n) c (N m n) (Z m n) (mix m n)
          (u ++ ((0, g - ref (faces (unit l))), f) :: v) := by
  obtain ⟨L, e⟩ := physical_row h hc β n sep
  have hsum : ((unit l, -ref (faces (unit l))) : Input) =
      (unit l, -g) + (0, g - ref (faces (unit l))) := by
    ext <;> simp [sub_eq_add_neg]
  rw [e, e, e, hsum, map_add, map_add]

/-! ## 2. `TargetBareTransport.probes` from single-insertion defect bounds and `bareBound` -/

/-- Exact `TargetBareTransport.probes` from finite-cutoff single-insertion face-defect bounds
whose spectator factor is controlled by `TargetBareTransport.bareBound`. -/
theorem probes_of_defect_and_bareBound
    (hb : bareBound p N c β mix)
    (hdef : ∀ (m : ℕ) (l : TargetLabelMotion.Index) (u v : Word Input) (f : Test),
      let a := unit l
      let t := (a, -ref (faces a))
      Separate (p m) (u ++ (t, f) :: v) →
      ∃ (η ρ : ℕ → ℝ), Tendsto η atTop (𝓝 0) ∧ Tendsto ρ atTop (𝓝 0) ∧
        ∀ᶠ n in atTop,
          ‖physical (p m) (β m n) c (N m n) (Z m n) (mix m n) (u ++ (t, f) :: v)‖ ≤
            η n * ‖bareValue (p m) (β m n) c (N m n) (mix m n) (words (replace ref) (u ++ v))‖ +
              ρ n) :
    probes p N c β Z mix ref := by
  intro m l u v f
  dsimp only
  intro sep
  obtain ⟨η, ρ, hη, hρ, hev⟩ := hdef m l u v f sep
  have hsep_spec : Separate (p m) (words (replace ref) (u ++ v)) :=
    (separate (replace ref)).mpr (separate_drop_slot sep)
  obtain ⟨C, hC⟩ := hb m _ hsep_spec
  let ηpos : ℕ → ℝ := fun n => max (η n) 0
  have hηpos : Tendsto ηpos atTop (𝓝 0) := by
    simpa only [ηpos, max_self] using hη.max (tendsto_const_nhds (x := (0 : ℝ)))
  have hlim : Tendsto (fun n => ηpos n * C + ρ n) atTop (𝓝 0) := by
    simpa only [zero_mul, zero_add] using (hηpos.mul_const C).add hρ
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hlim)
  filter_upwards [hev, hC] with n hn hCn
  have hη_le : η n * ‖bareValue (p m) (β m n) c (N m n) (mix m n) (words (replace ref) (u ++ v))‖ ≤
      ηpos n * C := by
    calc
      η n * ‖bareValue (p m) (β m n) c (N m n) (mix m n) (words (replace ref) (u ++ v))‖
          ≤ ηpos n *
              ‖bareValue (p m) (β m n) c (N m n) (mix m n) (words (replace ref) (u ++ v))‖ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ ≤ ηpos n * C := mul_le_mul_of_nonneg_left hCn (le_max_right _ _)
  linarith [hn, hη_le]

/-- Variant of `probes_of_defect_and_bareBound` with a direct nonnegative defect rate `0 ≤ η n`
(avoiding any sign subtlety). -/
theorem probes_of_nonneg_defect_and_bareBound
    (hb : bareBound p N c β mix)
    (hdef : ∀ (m : ℕ) (l : TargetLabelMotion.Index) (u v : Word Input) (f : Test),
      let a := unit l
      let t := (a, -ref (faces a))
      Separate (p m) (u ++ (t, f) :: v) →
      ∃ (η ρ : ℕ → ℝ), (∀ᶠ n in atTop, 0 ≤ η n) ∧ Tendsto η atTop (𝓝 0) ∧ Tendsto ρ atTop (𝓝 0) ∧
        ∀ᶠ n in atTop,
          ‖physical (p m) (β m n) c (N m n) (Z m n) (mix m n) (u ++ (t, f) :: v)‖ ≤
            η n * ‖bareValue (p m) (β m n) c (N m n) (mix m n) (words (replace ref) (u ++ v))‖ +
              ρ n) :
    probes p N c β Z mix ref := by
  intro m l u v f
  dsimp only
  intro sep
  obtain ⟨η, ρ, hη0, hη, hρ, hev⟩ := hdef m l u v f sep
  have hsep_spec : Separate (p m) (words (replace ref) (u ++ v)) :=
    (separate (replace ref)).mpr (separate_drop_slot sep)
  obtain ⟨C, hC⟩ := hb m _ hsep_spec
  have hlim : Tendsto (fun n => η n * C + ρ n) atTop (𝓝 0) := by
    simpa only [zero_mul, zero_add] using (hη.mul_const C).add hρ
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hlim)
  filter_upwards [hev, hC, hη0] with n hn hCn hηn
  exact hn.trans (add_le_add (mul_le_mul_of_nonneg_left hCn hηn) le_rfl)

/-- Exact `TargetBareTransport.probes` from the 3-term split at an approximate bare face field
`g n : Bare`:
1. Finite-cutoff face-defect error `(unit l, -g n)` bounded by `η₁ n * ‖bareValue (u ++ v)‖ + ρ₁ n`.
2. Spectator-replacement difference on the bare slot `(0, g n - ref (faces (unit l)))` bounded by `ρ₂ n`.
3. Pure-bare face-minus-reference difference `bareValue` bounded by `η₃ n * ‖bareValue (u ++ v)‖ + ρ₃ n`. -/
theorem probes_of_bare_face_defect
    (h : IsBare X mix ι) (hc : IsCutoff c) (hb : bareBound p N c β mix)
    (hdef : ∀ (m : ℕ) (l : TargetLabelMotion.Index) (u v : Word Input) (f : Test),
      let a := unit l
      Separate (p m) (u ++ ((a, -ref (faces a)), f) :: v) →
      ∃ (g : ℕ → Bare) (η₁ η₃ ρ₁ ρ₂ ρ₃ : ℕ → ℝ),
        (∀ᶠ n in atTop, 0 ≤ η₁ n) ∧ (∀ᶠ n in atTop, 0 ≤ η₃ n) ∧
        Tendsto η₁ atTop (𝓝 0) ∧ Tendsto η₃ atTop (𝓝 0) ∧
        Tendsto ρ₁ atTop (𝓝 0) ∧ Tendsto ρ₂ atTop (𝓝 0) ∧ Tendsto ρ₃ atTop (𝓝 0) ∧
        ∀ᶠ n in atTop,
          let spec := ‖bareValue (p m) (β m n) c (N m n) (mix m n) (words (replace ref) (u ++ v))‖
          let bdiff := bareValue (p m) (β m n) c (N m n) (mix m n)
            (words (replace ref) u ++ (g n - ref (faces a), f) :: words (replace ref) v)
          ‖physical (p m) (β m n) c (N m n) (Z m n) (mix m n)
              (u ++ ((a, -g n), f) :: v)‖ ≤ η₁ n * spec + ρ₁ n ∧
          ‖physical (p m) (β m n) c (N m n) (Z m n) (mix m n)
              (u ++ ((0, g n - ref (faces a)), f) :: v) - bdiff‖ ≤ ρ₂ n ∧
          ‖bdiff‖ ≤ η₃ n * spec + ρ₃ n) :
    probes p N c β Z mix ref := by
  refine probes_of_nonneg_defect_and_bareBound hb ?_
  intro m l u v f
  dsimp only
  intro sep
  obtain ⟨g, η₁, η₃, ρ₁, ρ₂, ρ₃, hη₁0, hη₃0, hη₁, hη₃, hρ₁, hρ₂, hρ₃, hev⟩ := hdef m l u v f sep
  refine ⟨fun n => η₁ n + η₃ n, fun n => ρ₁ n + ρ₂ n + ρ₃ n, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hη₁0, hη₃0] with n a1 a3 using add_nonneg a1 a3
  · simpa only [add_zero] using hη₁.add hη₃
  · simpa only [add_zero] using (hρ₁.add hρ₂).add hρ₃
  · filter_upwards [hev] with n ⟨e1, e2, e3⟩
    rw [probe_slot_split h hc β ref n l u v f (g n) sep]
    set s1 := physical (p m) (β m n) c (N m n) (Z m n) (mix m n) (u ++ ((unit l, -g n), f) :: v)
    set s2 := physical (p m) (β m n) c (N m n) (Z m n) (mix m n)
      (u ++ ((0, g n - ref (faces (unit l))), f) :: v)
    set bdiff := bareValue (p m) (β m n) c (N m n) (mix m n)
      (words (replace ref) u ++ (g n - ref (faces (unit l)), f) :: words (replace ref) v)
    have htri : ‖s1 + s2‖ ≤ ‖s1‖ + ‖s2 - bdiff‖ + ‖bdiff‖ := by
      calc
        ‖s1 + s2‖ = ‖s1 + (s2 - bdiff) + bdiff‖ := by congr 1; ring
        _ ≤ ‖s1 + (s2 - bdiff)‖ + ‖bdiff‖ := norm_add_le _ _
        _ ≤ ‖s1‖ + ‖s2 - bdiff‖ + ‖bdiff‖ := add_le_add (norm_add_le _ _) le_rfl
    linarith [htri, e1, e2, e3]

/-- Variant of `probes_of_bare_face_defect` where the bare face-minus-reference `bareValue`
difference is assumed directly to vanish along the cutoff sequence (`Tendsto ... atTop (𝓝 0)`). -/
theorem probes_of_bare_face_limit
    (h : IsBare X mix ι) (hc : IsCutoff c) (hb : bareBound p N c β mix)
    (hdef : ∀ (m : ℕ) (l : TargetLabelMotion.Index) (u v : Word Input) (f : Test),
      let a := unit l
      Separate (p m) (u ++ ((a, -ref (faces a)), f) :: v) →
      ∃ (g : ℕ → Bare) (η₁ ρ₁ ρ₂ : ℕ → ℝ),
        (∀ᶠ n in atTop, 0 ≤ η₁ n) ∧
        Tendsto η₁ atTop (𝓝 0) ∧ Tendsto ρ₁ atTop (𝓝 0) ∧ Tendsto ρ₂ atTop (𝓝 0) ∧
        Tendsto (fun n => bareValue (p m) (β m n) c (N m n) (mix m n)
          (words (replace ref) u ++ (g n - ref (faces a), f) :: words (replace ref) v)) atTop (𝓝 0) ∧
        ∀ᶠ n in atTop,
          let spec := ‖bareValue (p m) (β m n) c (N m n) (mix m n) (words (replace ref) (u ++ v))‖
          let bdiff := bareValue (p m) (β m n) c (N m n) (mix m n)
            (words (replace ref) u ++ (g n - ref (faces a), f) :: words (replace ref) v)
          ‖physical (p m) (β m n) c (N m n) (Z m n) (mix m n)
              (u ++ ((a, -g n), f) :: v)‖ ≤ η₁ n * spec + ρ₁ n ∧
          ‖physical (p m) (β m n) c (N m n) (Z m n) (mix m n)
              (u ++ ((0, g n - ref (faces a)), f) :: v) - bdiff‖ ≤ ρ₂ n) :
    probes p N c β Z mix ref := by
  refine probes_of_bare_face_defect h hc hb ?_
  intro m l u v f
  dsimp only
  intro sep
  obtain ⟨g, η₁, ρ₁, ρ₂, hη₁0, hη₁, hρ₁, hρ₂, hblim, hev⟩ := hdef m l u v f sep
  refine ⟨g, η₁, fun _ => 0, ρ₁, ρ₂,
    fun n => ‖bareValue (p m) (β m n) c (N m n) (mix m n)
      (words (replace ref) u ++ (g n - ref (faces (unit l)), f) :: words (replace ref) v)‖,
    hη₁0, .of_forall fun _ => le_rfl, hη₁, tendsto_const_nhds, hρ₁, hρ₂,
    tendsto_zero_iff_norm_tendsto_zero.mp hblim, ?_⟩
  exact hev.mono fun n ⟨e1, e2⟩ => ⟨e1, e2, by simp⟩

/-- Convenience variant taking a cutoff-independent spectator constant `M_spec` (e.g., from a
`TargetSourceMoments` moment bound) and a vanishing defect rate `δ n → 0`. -/
theorem probes_of_uniform_face_defect_bound
    (hdef : ∀ (m : ℕ) (l : TargetLabelMotion.Index) (u v : Word Input) (f : Test),
      let a := unit l
      let t := (a, -ref (faces a))
      Separate (p m) (u ++ (t, f) :: v) →
      ∃ (M_spec : ℝ) (δ : ℕ → ℝ), Tendsto δ atTop (𝓝 0) ∧
        ∀ᶠ n in atTop,
          ‖physical (p m) (β m n) c (N m n) (Z m n) (mix m n) (u ++ (t, f) :: v)‖ ≤
            δ n * M_spec) :
    probes p N c β Z mix ref := by
  intro m l u v f
  dsimp only
  intro sep
  obtain ⟨M_spec, δ, hδ, hev⟩ := hdef m l u v f sep
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (.of_forall fun _ => norm_nonneg _) hev ?_)
  simpa only [zero_mul] using hδ.mul_const M_spec

/-! ## 3. Wiring `TargetSourceMoments` (Step 14) into Row 10 -/

/-- Exact `TargetBareTransport.probes` obtained by supplying the spectator-word `bareBound`
directly from `TargetSourceMoments.BareWordRecursionData` via `bareBound_of_recursion`. -/
theorem probes_of_sourceRecursion_and_defect
    (h : IsBare X mix ι) (hc : IsCutoff c)
    (hrec : BareWordRecursionData.{u} p N c β mix)
    (hdef : ∀ (m : ℕ) (l : TargetLabelMotion.Index) (u v : Word Input) (f : Test),
      let a := unit l
      Separate (p m) (u ++ ((a, -ref (faces a)), f) :: v) →
      ∃ (g : ℕ → Bare) (η₁ η₃ ρ₁ ρ₂ ρ₃ : ℕ → ℝ),
        (∀ᶠ n in atTop, 0 ≤ η₁ n) ∧ (∀ᶠ n in atTop, 0 ≤ η₃ n) ∧
        Tendsto η₁ atTop (𝓝 0) ∧ Tendsto η₃ atTop (𝓝 0) ∧
        Tendsto ρ₁ atTop (𝓝 0) ∧ Tendsto ρ₂ atTop (𝓝 0) ∧ Tendsto ρ₃ atTop (𝓝 0) ∧
        ∀ᶠ n in atTop,
          let spec := ‖bareValue (p m) (β m n) c (N m n) (mix m n) (words (replace ref) (u ++ v))‖
          let bdiff := bareValue (p m) (β m n) c (N m n) (mix m n)
            (words (replace ref) u ++ (g n - ref (faces a), f) :: words (replace ref) v)
          ‖physical (p m) (β m n) c (N m n) (Z m n) (mix m n)
              (u ++ ((a, -g n), f) :: v)‖ ≤ η₁ n * spec + ρ₁ n ∧
          ‖physical (p m) (β m n) c (N m n) (Z m n) (mix m n)
              (u ++ ((0, g n - ref (faces a)), f) :: v) - bdiff‖ ≤ ρ₂ n ∧
          ‖bdiff‖ ≤ η₃ n * spec + ρ₃ n) :
    probes p N c β Z mix ref :=
  probes_of_bare_face_defect h hc (bareBound_of_recursion hrec) hdef

/-! ## 4. Subsequence-to-full-cutoff reduction via `TargetBareTransport.full_test` -/

/-- Under `X.Bounded c β` and `0 < p m`, `TargetBareTransport.probes` follows once the
face-minus-reference bare limit vanishes along every convergent cutoff subsequence `φ` (together
with vanishing defect and spectator-replacement errors). -/
theorem probes_of_subseq_face_defect
    (h : IsBare X mix ι) (hc : IsCutoff c) (hp : ∀ m, 0 < p m) (hb : X.Bounded c β)
    (hsub : ∀ (m : ℕ) (l : TargetLabelMotion.Index) (u v : Word Input) (f : Test),
      let a := unit l
      Separate (p m) (u ++ ((a, -ref (faces a)), f) :: v) →
      ∀ (φ : ℕ → ℕ) (T : ℕ → Word Bare → ℂ), StrictMono φ → bareLimit p N c β mix φ T →
        ∃ (g : Bare),
          Tendsto (fun n => physical (p m) (β m (φ n)) c (N m (φ n)) (Z m (φ n)) (mix m (φ n))
            (u ++ ((a, -g), f) :: v)) atTop (𝓝 0) ∧
          Tendsto (fun n => physical (p m) (β m (φ n)) c (N m (φ n)) (Z m (φ n)) (mix m (φ n))
            (u ++ ((0, g - ref (faces a)), f) :: v) -
            bareValue (p m) (β m (φ n)) c (N m (φ n)) (mix m (φ n))
              (words (replace ref) u ++ (g - ref (faces a), f) :: words (replace ref) v))
            atTop (𝓝 0) ∧
          T m (words (replace ref) u ++ (g - ref (faces a), f) :: words (replace ref) v) = 0) :
    probes p N c β Z mix ref := by
  intro m l u v f
  dsimp only
  intro sep
  have hval : (fun n => physical (p m) (β m n) c (N m n) (Z m n) (mix m n)
      (u ++ ((unit l, -ref (faces (unit l))), f) :: v)) =
      (fun n => X.value c β m n (words (evaluate X ι) (u ++ ((unit l, -ref (faces (unit l))), f) :: v))) :=
    funext fun n => (physical_eq h c β m n _).symm
  rw [hval]
  refine full_test hc hp hb _ 0 ?_
  intro φ S hφ hS
  have hblim : bareLimit p N c β mix φ (restrict ι S) := restrict_limit h hS
  obtain ⟨g, e1, e2, e3⟩ := hsub m l u v f sep φ (restrict ι S) hφ hblim
  have hsep_b : Separate (p m)
      (words (replace ref) u ++ (g - ref (faces (unit l)), f) :: words (replace ref) v) := by
    have hs := (separate (replace ref)).mpr (TargetBareTransport.insert sep (0, g - ref (faces (unit l))))
    rw [append] at hs
    simpa only [words, List.map_cons, replace, LinearMap.coprod_apply, map_zero,
      LinearMap.id_apply, zero_add] using hs
  have hbl := hblim m _ hsep_b
  rw [e3] at hbl
  have htot := (e1.add e2).add hbl
  simp only [add_zero] at htot
  refine htot.congr' (.of_forall fun n => ?_)
  dsimp only [Function.comp_apply]
  rw [physical_eq h c β m (φ n), probe_slot_split h hc β ref (φ n) l u v f g sep]
  ring

/-! ## 5. Downstream composition: `probes → marked ∧ NullReference ∧ Bounded` -/

/-- Compose `TargetBareTransport.probes` with `probes_iff`, `marked_iff`, `null_of_slots`,
and `bounded_of_marked` to produce `marked`, `NullReference`, and `RawArray.Bounded` for the
alternating reference `ref.comp faces`. -/
theorem marked_and_null_and_bounded_of_probes
    (h : IsBare X mix ι) (hc : IsCutoff c)
    (hb : bareBound p N c β mix) (h26 : probes p N c β Z mix ref) :
    marked p N c β Z mix (ref.comp faces) ∧
    NullReference X ι c β (ref.comp faces) ∧
    X.Bounded c β := by
  have hm : marked p N c β Z mix (ref.comp faces) := (probes_iff h hc).mp h26
  exact ⟨hm, null_of_slots ((marked_iff h).mp hm), bounded_of_marked h hc hb hm⟩

end TargetManyComparison
