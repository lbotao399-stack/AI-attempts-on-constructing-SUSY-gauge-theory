import Recon.Proof.PointChain
import Recon.Proof.Damping
import Recon.Proof.ChainLimit
import LatticeGap.Checks.Tube

/-! # The node `Boundary`

`W z = ⟪Ω, A(z + iσ)⟫` for large `σ`. It does not depend on `σ`: along a common shift `t` of all times the function is constant for real `t`, because
the vacuum is invariant, and it is holomorphic in the upper half plane. The boundary value is `PointChain` with `ChainLimit`. -/

noncomputable section

open scoped ContDiff SchwartzMap InnerProductSpace Topology ComplexConjugate
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

-- This instance on `Pts E k` also applies to `E4`, beside the usual one.
attribute [-instance] SchwartzKernel.instMeasurableSpacePts

namespace Recon

/-- The condition of `tubeP` on the first point alone, and `tube` on the others. -/
theorem mem_tubeP {k : ℕ} {z : Fin k → Fin 4 → ℂ} : z ∈ tubeP k ↔ z ∈ tube k ∧ ∀ j : Fin k, j.val = 0 →
    0 < (z j 0).im ∧ ∑ s : Fin 3, (z j s.succ).im ^ 2 < (z j 0).im ^ 2 := by
  constructor
  · intro h
    refine ⟨fun i j ij => ?_, fun j hj => ?_⟩
    · simpa using h i.succ j.succ (by simpa using ij)
    · simpa using h 0 j.succ (by simpa using hj)
  · rintro ⟨h, h0⟩ i j ij
    revert ij
    refine Fin.cases (fun ij => absurd ij (by simp)) (fun j ij => ?_) j
    revert ij
    refine Fin.cases (fun ij => ?_) (fun i ij => ?_) i
    · simpa using h0 j (by simpa using ij.symm)
    · simpa using h i j (by simpa using ij)

theorem tubeP_open (k : ℕ) : IsOpen (tubeP k) := by
  have c : Continuous fun z : Fin k → Fin 4 → ℂ => (Fin.cons 0 z : Fin (k + 1) → Fin 4 → ℂ) :=
    continuous_pi fun j => Fin.cases (by simpa using continuous_const) (fun j => by simpa using continuous_apply j) j
  exact tube_open.preimage c

/-- All points moved by the complex time `t`. -/
def shift {k : ℕ} (z : Fin k → Fin 4 → ℂ) (t : ℂ) : Fin k → Fin 4 → ℂ := fun j μ => z j μ + if μ = 0 then t else 0

theorem shift_diff {k : ℕ} (z : Fin k → Fin 4 → ℂ) : Differentiable ℂ (shift z) := by
  refine differentiable_pi.mpr fun j => differentiable_pi.mpr fun μ => ?_
  unfold shift
  split_ifs <;> fun_prop

theorem upAll_diff {k : ℕ} (σ : ℝ) : Differentiable ℂ (upAll σ : (Fin k → Fin 4 → ℂ) → _) := by
  refine differentiable_pi.mpr fun j => differentiable_pi.mpr fun μ => ?_
  unfold upAll
  fun_prop

theorem upAll_upAll {k : ℕ} (σ τ : ℝ) (z : Fin k → Fin 4 → ℂ) : upAll σ (upAll τ z) = upAll (σ + τ) z := by
  funext j μ
  simp only [upAll]
  split_ifs
  · push_cast; ring
  · simp

theorem shift_tube {k : ℕ} {z : Fin k → Fin 4 → ℂ} (h : z ∈ tube k) (t : ℂ) : shift z t ∈ tube k := fun i j ij => by
  simpa [shift, Fin.succ_ne_zero] using h i j ij

theorem shift_mem {k : ℕ} {z : Fin k → Fin 4 → ℂ} (h : z ∈ tubeP k) {t : ℂ} (ht : 0 ≤ t.im) : shift z t ∈ tubeP k := by
  rw [mem_tubeP] at h ⊢
  refine ⟨shift_tube h.1 t, fun j hj => ?_⟩
  obtain ⟨a, b⟩ := h.2 j hj
  simp only [shift, if_true, Fin.succ_ne_zero, if_false, add_zero, add_im]
  exact ⟨by linarith, b.trans_le (by gcongr; linarith)⟩

/-- A shift that moves all points of the tube with `z` into `tubeP`. -/
def far {k : ℕ} (z : Fin k → Fin 4 → ℂ) : ℝ := 1 + ∑ j, ∑ μ, |(z j μ).im|

theorem far_pos {k : ℕ} (z : Fin k → Fin 4 → ℂ) : 0 < far z := by unfold far; positivity

theorem far_mem {k : ℕ} {z : Fin k → Fin 4 → ℂ} (h : z ∈ tube k) : upAll (far z) z ∈ tubeP k := by
  refine mem_tubeP.mpr ⟨shift_tube h ((far z : ℂ) * I), fun j _ => ?_⟩
  have l : 1 + (|(z j 0).im| + ∑ s : Fin 3, |(z j s.succ).im|) ≤ far z := by
    rw [← Fin.sum_univ_succ (fun μ => |(z j μ).im|)]
    exact add_le_add_left (Finset.single_le_sum (f := fun j => ∑ μ, |(z j μ).im|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)) 1
  have p : 0 ≤ ∑ s : Fin 3, |(z j s.succ).im| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have a := neg_abs_le (z j 0).im
  have q : ∑ s : Fin 3, (z j s.succ).im ^ 2 ≤ (∑ s : Fin 3, |(z j s.succ).im|) ^ 2 := by
    simp only [← sq_abs (z j _).im]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
  have e0 : (upAll (far z) z j 0).im = (z j 0).im + far z := by simp [upAll]
  have es (s : Fin 3) : (upAll (far z) z j s.succ).im = (z j s.succ).im := by simp [upAll, Fin.succ_ne_zero]
  simp only [e0, es]
  exact ⟨by linarith, q.trans_lt (by gcongr; linarith)⟩

section
variable {T : Theory} {κ : ℝ → Test} {A : ∀ k, (Fin k → T.L) → (Fin k → Fin 4 → ℂ) → T.U.smooth}

/-- The vacuum component does not change under a common imaginary shift. -/
theorem shift_const (hT : Core T) (hA : PointField T κ A) {k : ℕ} (V : Fin k → T.L) {z : Fin k → Fin 4 → ℂ} (hz : z ∈ tubeP k) {σ : ℝ}
    (hσ : 0 ≤ σ) : ⟪(T.Ω : T.H), (A k V (upAll σ z) : T.H)⟫_ℂ = ⟪(T.Ω : T.H), (A k V z : T.H)⟫_ℂ := by
  let g : ℂ → ℂ := fun t => ⟪(T.Ω : T.H), (A k V (shift z t) : T.H)⟫_ℂ - ⟪(T.Ω : T.H), (A k V z : T.H)⟫_ℂ
  have d := hA.hol k V T.Ω
  have m : Set.MapsTo (shift z) {t : ℂ | 0 ≤ t.im} (tubeP k) := fun t ht => shift_mem hz ht
  have := halfPlane g ((d.continuousOn.comp (shift_diff z).continuous.continuousOn m).sub continuousOn_const)
    ((d.comp (shift_diff z).differentiableOn fun t (ht : 0 < t.im) => m ht.le).sub (differentiableOn_const _)) (fun t => ?_) ((σ : ℂ) * I) (by simpa)
  · exact sub_eq_zero.mp this
  · have e : shift z t = fun j μ => z j μ + ((t • e0 : E4) μ : ℂ) := by
      funext j μ
      by_cases h : μ = 0 <;> simp [shift, h, e0]
    show ⟪(T.Ω : T.H), (A k V (shift z t) : T.H)⟫_ℂ - _ = 0
    rw [e, ← hA.trans k V (t • e0) z hz, sub_eq_zero]
    nth_rewrite 1 [← hT.vacuum_trans (t • e0)]
    exact (T.U.trans _).inner_map_map _ _

theorem shift_any (hT : Core T) (hA : PointField T κ A) {k : ℕ} (V : Fin k → T.L) {z : Fin k → Fin 4 → ℂ} {σ τ : ℝ}
    (hσ : upAll σ z ∈ tubeP k) (hτ : upAll τ z ∈ tubeP k) :
    ⟪(T.Ω : T.H), (A k V (upAll σ z) : T.H)⟫_ℂ = ⟪(T.Ω : T.H), (A k V (upAll τ z) : T.H)⟫_ℂ := by
  rcases le_total σ τ with l | l
  · have := shift_const hT hA V hσ (sub_nonneg.mpr l)
    rwa [upAll_upAll, sub_add_cancel, eq_comm] at this
  · have := shift_const hT hA V hτ (sub_nonneg.mpr l)
    rwa [upAll_upAll, sub_add_cancel] at this

/-- The heat operators do not change the vacuum component. -/
theorem vacuum_heat (hT : Core T) (hκ : IsHeat κ) {ε : ℝ} (hε : 0 < ε) (v : T.H) :
    ⟪(T.Ω : T.H), Band.smear T.U (κ ε) v⟫_ℂ = ⟪(T.Ω : T.H), v⟫_ℂ := by
  obtain ⟨β, hβ, e⟩ := hκ
  have o : ∫ x, κ ε x = 1 := by
    have := e ε hε 0
    rw [hβ 0 (by simp [forwardCone, spaceSq])] at this
    simpa [PoincareRep.symbol] using this
  rw [Band.smear_apply, ← integral_inner (T.U.smear_integrable (κ ε) v)]
  have i (x : E4) : ⟪(T.Ω : T.H), κ ε x • T.U.trans x v⟫_ℂ = κ ε x * ⟪(T.Ω : T.H), v⟫_ℂ := by
    rw [inner_smul_right]
    nth_rewrite 1 [← hT.vacuum_trans x]
    rw [(T.U.trans x).inner_map_map]
  simp only [i]
  rw [integral_mul_const, o, one_mul]

end

/-- **The node `Boundary`.** -/
theorem boundary : Boundary := by
  intro T hT κ hκ A hA k V
  let W : (Fin k → Fin 4 → ℂ) → ℂ := fun z => ⟪(T.Ω : T.H), (A k V (upAll (far z) z) : T.H)⟫_ℂ
  -- any shift into `tubeP` gives the value
  have hW {z : Fin k → Fin 4 → ℂ} (hz : z ∈ tube k) {σ : ℝ} (hσ : upAll σ z ∈ tubeP k) : W z = ⟪(T.Ω : T.H), (A k V (upAll σ z) : T.H)⟫_ℂ :=
    shift_any hT hA V (far_mem hz) hσ
  refine ⟨W, ⟨fun z hz => ?_, fun h ch => ?_⟩, fun z hz => shift_const hT hA V hz (far_pos z).le, fun z hz σ => ?_⟩
  · have n : ∀ᶠ y in 𝓝 z, y ∈ tube k ∧ upAll (far z) y ∈ tubeP k :=
      Filter.Eventually.and (tube_open.mem_nhds hz) ((upAll_diff (far z)).continuous.continuousAt.eventually ((tubeP_open k).mem_nhds (far_mem hz)))
    have d := ((hA.hol k V T.Ω).differentiableAt ((tubeP_open k).mem_nhds (far_mem hz))).comp z (upAll_diff (far z)).differentiableAt
    exact (d.congr_of_eventuallyEq (n.mono fun y hy => hW hy.1 hy.2)).differentiableWithinAt
  · cases k with
    | zero =>
      refine tendsto_const_nhds.congr fun ε => ?_
      simp [W, hA.zero, integral_unique, Measure.real, volume_pi]
    | succ n =>
      obtain ⟨β, hβ, e⟩ := id hκ
      have l := chainLimit_of damping T hT β κ hβ e n V h 0
      have z0 (v : T.U.smooth) : T.U.energy 0 v = v := by simp [PoincareRep.energy]
      simp only [z0] at l
      refine ((tendsto_const_nhds (x := (T.Ω : T.H))).inner l).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε : 0 < ε := hε
      rw [← vacuum_heat hT hκ hε, ← pointChain T hT κ hκ A hA n V h ch ε hε T.Ω]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have s : upAll ε (fun j μ => (x j μ : ℂ) + if μ = 0 then (ε * j.val : ℝ) * I else 0) = pts ε x := by
        funext j μ
        simp only [upAll, pts]
        split_ifs
        · push_cast; ring
        · simp
      have p := pts_mem hε x
      have t : (fun j μ => (x j μ : ℂ) + if μ = 0 then (ε * j.val : ℝ) * I else 0) ∈ tube (n + 1) := by
        have := shift_tube (mem_tubeP.mp p).1 (((-ε : ℝ) : ℂ) * I)
        rw [← s] at this
        convert this using 1
        funext j μ
        simp only [shift, upAll]
        split_ifs
        · push_cast; ring
        · simp
      have w := hW t (σ := ε) (by rw [s]; exact p)
      rw [s] at w
      show _ = W _ * _
      rw [w, mul_comm]
      rfl
  · have t : upAll σ z ∈ tube k := shift_tube hz ((σ : ℂ) * I)
    have m := far_mem t
    rw [upAll_upAll] at m
    refine Eq.trans ?_ (hW hz m).symm
    show ⟪(T.Ω : T.H), (A k V (upAll _ (upAll σ z)) : T.H)⟫_ℂ = _
    rw [upAll_upAll]

example : Boundary := boundary

end Recon
