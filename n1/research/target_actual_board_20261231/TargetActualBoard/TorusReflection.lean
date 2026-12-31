import Paper.Target
import Paper.Average
import Paper.Step03
import TargetCellBounds.Moves
import TargetProductReadings.FineLaw
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Group.Measure

/-! # Exact cut-preserving linear reflection of `Paper.Target` and cell-wall alignment

Proves:
1. Exact invariance of `Paper.latticeIntegral` and `Paper.expectation` under the cut-preserving
   linear spatial/temporal reflection along every axis `μ : Fin 4` (with nonabelian SU(2) Haar
   inversion invariance, Wilson weight + cutoff invariance, overlap covariance, and determinant-1
   Berezin change of variables).
2. Exact geometric alignment on any tiled even torus `N.val = 2 * H * m`: the literal
   `Paper.opposite N` seam reflection `reflectSite (opposite N) μ` intertwines with
   `TargetReconstruction.Cells.reflect μ` (`-1 - c`) on `Cell H = Fin 4 → ZMod (2 * H)`, with the
   AP seam `opposite N μ = H * m` sitting directly on the half-torus reflection wall. -/

set_option autoImplicit false
noncomputable section

namespace TargetActualBoard
open Paper Complex Matrix MeasureTheory TargetReconstruction.Cells TargetReconstruction.UniformOrder
open scoped BigOperators ENNReal Matrix.Norms.L2Operator

variable {N : ℕ+}

/-! ## 1. Cut-preserving reflection on coarse and doubled fine tori -/

/-- Cut-preserving coordinate reflection `x ↦ 2 c + 1 - x` on `ZMod n`. -/
def cutReflectCoord {n : ℕ} (c x : ZMod n) : ZMod n := 2 * c + 1 - x

theorem cutReflectCoord_involutive {n : ℕ} (c x : ZMod n) :
    cutReflectCoord c (cutReflectCoord c x) = x := by
  unfold cutReflectCoord; ring

theorem cutReflectCoord_next_is_cut_iff {n : ℕ} (c x : ZMod n) :
    cutReflectCoord c (x + 1) = c ↔ x = c := by
  unfold cutReflectCoord
  constructor
  · intro h; linear_combination -h
  · intro h; rw [h]; ring

/-- Coarse site reflection preserving the AP seam `cut`. -/
def reflectSite (cut : Paper.Lattice N) (μ : Fin 4) (x : Paper.Lattice N) : Paper.Lattice N :=
  fun i => if i = μ then cutReflectCoord (cut i) (x i) else x i

theorem reflectSite_involutive (cut : Paper.Lattice N) (μ : Fin 4) :
    Function.Involutive (reflectSite cut μ) := by
  intro x; funext i
  by_cases h : i = μ <;> simp [reflectSite, h, cutReflectCoord_involutive]

theorem reflectSite_shift (cut : Paper.Lattice N) (μ i : Fin 4) (x : Paper.Lattice N) :
    reflectSite cut μ (x + unitStep i) =
      if i = μ then reflectSite cut μ x - unitStep i else reflectSite cut μ x + unitStep i := by
  funext j
  by_cases h : i = μ
  · subst i
    by_cases k : j = μ
    · subst j; simp [reflectSite, unitStep, cutReflectCoord]; ring
    · simp [reflectSite, k, unitStep]
  · by_cases k : j = μ
    · subst j; simp [reflectSite, unitStep, h, Ne.symm h]
    · simp [reflectSite, k, h, unitStep]

/-- Coarse gauge-link reflection along axis `μ`. -/
def reflectGauge (cut : Paper.Lattice N) (μ : Fin 4) (U : GaugeField N) : GaugeField N :=
  fun p => if p.2 = μ then (U (reflectSite cut μ (p.1 + unitStep p.2), p.2))⁻¹
    else U (reflectSite cut μ p.1, p.2)

def reflectComponent (cut : Paper.Lattice N) (μ : Fin 4) (p : Component N) : Component N :=
  (reflectSite cut μ p.1, p.2)

theorem reflectComponent_involutive (cut : Paper.Lattice N) (μ : Fin 4) :
    Function.Involutive (reflectComponent cut μ) := by
  intro ⟨x, s, a⟩; simp [reflectComponent, reflectSite_involutive cut μ x]

/-! ## 2. Exact alignment with `TargetCellBounds.Moves.reflect` on `N = 2 * H * m` -/

/-- On any even torus `N.val = 2 * H * m`, the literal `opposite N` seam satisfies
`cutReflectCoord (opposite N μ) x = 1 - x`. -/
theorem opposite_cutReflectCoord_even {H m : ℕ} (hN : N.val = 2 * H * m)
    (μ : Fin 4) (x : ZMod N.val) :
    cutReflectCoord (opposite N μ) x = 1 - x := by
  unfold cutReflectCoord opposite
  have hdiv : N.val / 2 = H * m := by
    rw [hN, mul_assoc, Nat.mul_div_right _ (by decide)]
  have h2 : (2 : ZMod N.val) * ((N.val / 2 : ℕ) : ZMod N.val) = 0 := by
    rw [hdiv, ← Nat.cast_ofNat, ← Nat.cast_mul, ← mul_assoc, ← hN, ZMod.natCast_self]
  linear_combination h2

/-- Shifted cell index on `N.val = 2 * H * m`: cell `0` is `{1, ..., m}`, ..., cell `H - 1` ends
at the AP seam `opposite N μ = H * m`, and cell `H` begins at `H * m + 1`. -/
def shiftedCellOf {H m : ℕ} (x : Paper.Lattice N) : Cell H :=
  fun ν => (((x ν - 1).val / m : ℕ) : ZMod (2 * H))

/-- Exact geometric alignment: `Paper.Target`'s cut-preserving site reflection `reflectSite (opposite N) μ`
maps every shifted cell `c : Cell H` to `TargetReconstruction.Cells.reflect μ c = -1 - c`. -/
theorem reflectSite_shiftedCellOf {H m : ℕ} [NeZero H] [NeZero m]
    (hN : N.val = 2 * H * m) (μ : Fin 4) (x : Paper.Lattice N) :
    shiftedCellOf (H := H) (m := m) (reflectSite (opposite N) μ x) =
      TargetReconstruction.Cells.reflect μ (shiftedCellOf (H := H) (m := m) x) := by
  haveI : NeZero N.val := ⟨N.pos.ne'⟩
  have hH : 0 < H := Nat.pos_of_ne_zero (NeZero.ne H)
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  funext ν
  by_cases hν : ν = μ
  · subst hν
    simp only [shiftedCellOf, reflectSite, if_true, TargetReconstruction.Cells.reflect,
      opposite_cutReflectCoord_even hN ν]
    set y : ZMod N.val := x ν - 1
    have heq : (1 - x ν) - 1 = -1 - y := by simp only [y]; ring
    rw [heq]
    have hlt : y.val < 2 * H * m := by rw [← hN]; exact y.val_lt
    have hval : (-1 - y : ZMod N.val).val = (2 * H * m - 1) - y.val := by
      have hcast : (((2 * H * m - 1) - y.val : ℕ) : ZMod N.val) = -1 - y := by
        have hsum : ((2 * H * m - 1) - y.val) + (y.val + 1) = N.val := by omega
        have hc := congrArg (fun k : ℕ => (k : ZMod N.val)) hsum
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val,
          ZMod.natCast_self] at hc
        linear_combination hc
      rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hval]
    have hdiv : ((2 * H * m - 1) - y.val) / m = (2 * H - 1) - y.val / m := by
      have hq : y.val / m < 2 * H := (Nat.div_lt_iff_lt_mul hm).mpr hlt
      have hr : y.val % m < m := Nat.mod_lt _ hm
      have hdecomp : (2 * H * m - 1) - y.val =
          ((2 * H - 1) - y.val / m) * m + (m - 1 - y.val % m) := by
        have hdm := Nat.div_add_mod y.val m
        zify [show y.val ≤ 2 * H * m - 1 by omega, show y.val / m ≤ 2 * H - 1 by omega,
          show 1 ≤ 2 * H by omega, show 1 ≤ 2 * H * m by omega,
          show y.val % m ≤ m - 1 by omega, show 1 ≤ m by omega] at hdm ⊢
        linarith
      have hrem : m - 1 - y.val % m < m := by omega
      rw [hdecomp, mul_comm ((2 * H - 1) - y.val / m) m, Nat.mul_add_div hm,
        Nat.div_eq_of_lt hrem, add_zero]
    rw [hdiv]
    have hq : y.val / m < 2 * H := (Nat.div_lt_iff_lt_mul hm).mpr hlt
    have hsum2 : ((2 * H - 1) - y.val / m) + (y.val / m + 1) = 2 * H := by omega
    have hc2 := congrArg (fun k : ℕ => (k : ZMod (2 * H))) hsum2
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, ZMod.natCast_self] at hc2
    linear_combination hc2
  · simp [shiftedCellOf, reflectSite, TargetReconstruction.Cells.reflect, hν]

/-! ## 3. Nonabelian SU(2) Haar inversion invariance and doubled fine reflection -/

/-- Finite normalized left-invariant measure on a measurable group is inversion invariant. -/
theorem probability_left_invariant_inv {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] (μ : Measure G)
    [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ] : Measure.IsInvInvariant μ := by
  constructor
  change Measure.map Inv.inv μ = μ
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply measurable_inv hs]
  let f : G → ℝ≥0∞ := s.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hs
  have hxy : Measurable (fun p : G × G => f (p.1⁻¹ * p.2)) :=
    hf.comp (measurable_fst.inv.mul measurable_snd)
  have hx (x : G) : (∫⁻ y, f (x⁻¹ * y) ∂μ) = ∫⁻ y, f y ∂μ :=
    (measurePreserving_mul_left μ x⁻¹).lintegral_comp hf
  have hy (y : G) : (∫⁻ x, f (x⁻¹ * y) ∂μ) = ∫⁻ x, f x⁻¹ ∂μ := by
    have hfy : Measurable (fun x : G => f (x⁻¹ * y)) :=
      hf.comp (measurable_inv.mul measurable_const)
    have hh := (measurePreserving_mul_left μ y).lintegral_comp hfy
    change (∫⁻ z, f ((y * z)⁻¹ * y) ∂μ) = ∫⁻ x, f (x⁻¹ * y) ∂μ at hh
    simpa [_root_.mul_inv_rev, mul_assoc] using hh.symm
  have hswap := lintegral_lintegral_swap (μ := μ) (ν := μ)
    (f := fun x y => f (x⁻¹ * y)) hxy.aemeasurable
  have hinv : (∫⁻ y, f y ∂μ) = ∫⁻ x, f x⁻¹ ∂μ := by
    calc
      _ = ∫⁻ x, ∫⁻ y, f (x⁻¹ * y) ∂μ ∂μ := by simp_rw [hx]; simp
      _ = ∫⁻ y, ∫⁻ x, f (x⁻¹ * y) ∂μ ∂μ := hswap
      _ = _ := by simp_rw [hy]; simp
  have h1 : (∫⁻ x, f x ∂μ) = μ s := by simp [f, lintegral_indicator_const hs]
  have h2 : (∫⁻ x, f x⁻¹ ∂μ) = μ (Inv.inv ⁻¹' s) := by
    simpa [f] using (lintegral_indicator_const_comp (μ := μ) (f := Inv.inv) measurable_inv hs 1)
  rw [← h2, ← h1, hinv]

theorem actual_haar_invInvariant : Measure.IsInvInvariant haar :=
  probability_left_invariant_inv haar

private def doubleInt (N : ℕ+) : ℤ →+ ZMod (N * 2 : ℕ+).val where
  toFun z := 2 * (z : ZMod (N * 2 : ℕ+).val)
  map_zero' := by rw [Int.cast_zero, mul_zero]
  map_add' x y := by rw [Int.cast_add, mul_add]

private def doubleCoord (N : ℕ+) : ZMod N.val →+ ZMod (N * 2 : ℕ+).val :=
  ZMod.lift N.val ⟨doubleInt N, by
    change 2 * ((N.val : ℤ) : ZMod (N * 2 : ℕ+).val) = 0
    rw [Int.cast_natCast]
    calc
      2 * (N.val : ZMod (N * 2 : ℕ+).val) = (((N * 2 : ℕ+).val : ℕ) : ZMod (N * 2 : ℕ+).val) := by
        change 2 * (N.val : ZMod (N * 2 : ℕ+).val) = ((N.val * 2 : ℕ) : ZMod (N * 2 : ℕ+).val)
        rw [Nat.cast_mul, Nat.cast_two]; exact mul_comm _ _
      _ = 0 := ZMod.natCast_self (N * 2 : ℕ+).val⟩

private theorem doubleCoord_apply (N : ℕ+) (x : ZMod N.val) :
    doubleCoord N x = 2 * (x.val : ZMod (N * 2 : ℕ+).val) := by
  haveI : NeZero N.val := ⟨N.pos.ne'⟩
  have h : ((x.val : ℤ) : ZMod N.val) = x := by
    rw [ZMod.natCast_val]; exact ZMod.intCast_zmod_cast x
  calc
    _ = doubleCoord N ((x.val : ℤ) : ZMod N.val) := congrArg _ h.symm
    _ = _ := by
      unfold doubleCoord; rw [ZMod.lift_coe]
      change 2 * ((x.val : ℤ) : ZMod (N * 2 : ℕ+).val) = _
      rw [Int.cast_natCast]

private theorem doubleCoord_one (N : ℕ+) : doubleCoord N 1 = 2 := by
  have h : ((1 : ℤ) : ZMod N.val) = 1 := Int.cast_one
  rw [← h]; unfold doubleCoord; rw [ZMod.lift_coe]
  change 2 * ((1 : ℤ) : ZMod (N * 2 : ℕ+).val) = 2
  rw [Int.cast_one, mul_one]

private theorem fineSite_double (x : Paper.Lattice N) (j : Fin 4) :
    fineSite x j = doubleCoord N (x j) + 1 := by
  simp only [fineSite, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  change 2 * (x j).val + 1 = doubleCoord N (x j) + 1
  rw [doubleCoord_apply]

/-- Doubled-fine site reflection aligned to coarse AP cut `cut`. -/
def doubledReflectSite (cut : Paper.Lattice N) (μ : Fin 4) (y : Paper.Lattice (N * 2)) :
    Paper.Lattice (N * 2) :=
  fun j => if j = μ then 2 * doubleCoord N (cut j) + 4 - y j else y j

theorem doubledReflectSite_involutive (cut : Paper.Lattice N) (μ : Fin 4) :
    Function.Involutive (doubledReflectSite cut μ) := by
  intro y; funext j
  by_cases h : j = μ
  · subst j; simp only [doubledReflectSite, if_true]; ring
  · simp [doubledReflectSite, h]

theorem doubledReflectSite_step (cut : Paper.Lattice N) (μ i : Fin 4) (y : Paper.Lattice (N * 2)) :
    doubledReflectSite cut μ (y + unitStep i) =
      if i = μ then doubledReflectSite cut μ y - unitStep i
      else doubledReflectSite cut μ y + unitStep i := by
  funext j
  by_cases h : i = μ
  · subst i
    by_cases k : j = μ
    · subst j; simp only [doubledReflectSite, Pi.add_apply, Pi.sub_apply, unitStep, if_true]; abel
    · simp only [doubledReflectSite, Pi.add_apply, Pi.sub_apply, unitStep, if_neg k, if_true,
        Pi.single_eq_of_ne k, add_zero, sub_zero]
  · by_cases k : j = μ
    · subst j
      simp only [doubledReflectSite, Pi.add_apply, unitStep, if_neg h, if_true,
        Pi.single_eq_of_ne (Ne.symm h), add_zero]
    · simp only [doubledReflectSite, Pi.add_apply, unitStep, if_neg h, if_neg k]

theorem doubledReflectSite_fineSite (cut : Paper.Lattice N) (μ : Fin 4) (x : Paper.Lattice N) :
    doubledReflectSite cut μ (fineSite x) = fineSite (reflectSite cut μ x) := by
  funext j
  by_cases h : j = μ
  · subst j
    simp only [doubledReflectSite, if_true, fineSite_double]
    simp only [reflectSite, if_true, cutReflectCoord]
    rw [map_sub, map_add, two_mul (cut μ), map_add, doubleCoord_one]
    ring
  · simp only [doubledReflectSite, if_neg h, fineSite_double, reflectSite]

/-- Doubled-fine gauge-link reflection along axis `μ`. -/
def doubledReflectGauge (cut : Paper.Lattice N) (μ : Fin 4) (U : GaugeField (N * 2)) :
    GaugeField (N * 2) :=
  fun e => if e.2 = μ then (U (doubledReflectSite cut μ (e.1 + unitStep e.2), e.2))⁻¹
    else U (doubledReflectSite cut μ e.1, e.2)

private def doubledReflectStoredLink (cut : Paper.Lattice N) (μ : Fin 4) :
    Paper.Lattice (N * 2) × Fin 4 → Paper.Lattice (N * 2) × Fin 4 :=
  fun e => (if e.2 = μ then doubledReflectSite cut μ (e.1 + unitStep e.2)
    else doubledReflectSite cut μ e.1, e.2)

private theorem doubledReflectStoredLink_involutive (cut : Paper.Lattice N) (μ : Fin 4) :
    Function.Involutive (doubledReflectStoredLink cut μ) := by
  rintro ⟨x, i⟩
  by_cases h : i = μ
  · subst i
    have hz := doubledReflectSite_step cut μ μ x
    rw [if_pos rfl] at hz
    have hh : doubledReflectSite cut μ (doubledReflectSite cut μ (x + unitStep μ) + unitStep μ) = x := by
      rw [hz, sub_add_cancel, doubledReflectSite_involutive cut μ x]
    simp [doubledReflectStoredLink, hh]
  · simp [doubledReflectStoredLink, h, doubledReflectSite_involutive cut μ x]

theorem doubledReflectGauge_involutive (cut : Paper.Lattice N) (μ : Fin 4) :
    Function.Involutive (doubledReflectGauge cut μ) := by
  intro U; funext e
  have hst : ∀ V (p : Paper.Lattice (N * 2) × Fin 4),
      doubledReflectGauge cut μ V p =
        if p.2 = μ then (V (doubledReflectStoredLink cut μ p))⁻¹
        else V (doubledReflectStoredLink cut μ p) := by
    intro V p; by_cases h : p.2 = μ <;> simp [doubledReflectGauge, doubledReflectStoredLink, h]
  rw [hst, hst]
  have he : (doubledReflectStoredLink cut μ e).2 = e.2 := rfl
  rw [he]
  by_cases h : e.2 = μ <;> simp [h, doubledReflectStoredLink_involutive cut μ e]

/-- Exact product-Haar invariance under doubled-fine reflection. -/
theorem actual_doubled_reflect_Haar (cut : Paper.Lattice N) (μ : Fin 4) :
    MeasurePreserving (doubledReflectGauge cut μ) (gaugeMeasure (N * 2)) (gaugeMeasure (N * 2)) := by
  classical
  letI := actual_haar_invInvariant
  let L := Paper.Lattice (N * 2) × Fin 4
  let E : L ≃ L := ⟨doubledReflectStoredLink cut μ, doubledReflectStoredLink cut μ,
    doubledReflectStoredLink_involutive cut μ, doubledReflectStoredLink_involutive cut μ⟩
  let m := gaugeMeasure (N * 2)
  have hp : MeasurePreserving
      (fun (u : GaugeField (N * 2)) e => u (doubledReflectStoredLink cut μ e)) m m := by
    have hfun : (fun (u : GaugeField (N * 2)) e => u (doubledReflectStoredLink cut μ e)) =
        (MeasurableEquiv.piCongrLeft (fun _ : L => SU2) E : (L → SU2) → (L → SU2)) := by
      funext u e
      have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : L => SU2) E u (E e)
      have he : E (E e) = e := doubledReflectStoredLink_involutive cut μ e
      rw [he] at h
      exact h.symm
    rw [hfun]
    exact measurePreserving_piCongrLeft (α := fun _ : L => SU2) (fun _ => haar) E
  have hi : MeasurePreserving
      (fun (u : GaugeField (N * 2)) e => if e.2 = μ then (u e)⁻¹ else u e) m m := by
    change MeasurePreserving (fun (u : L → SU2) e => if e.2 = μ then (u e)⁻¹ else u e)
      (Measure.pi fun _ : L => haar) (Measure.pi fun _ : L => haar)
    exact measurePreserving_pi (fun _ : L => haar) (fun _ : L => haar)
      (f := fun e (g : SU2) => if e.2 = μ then g⁻¹ else g) (by
        intro e
        by_cases h : e.2 = μ
        · simpa [h] using Measure.measurePreserving_inv haar
        · simp only [h, if_false]; exact MeasurePreserving.id haar)
  have hcomp := hi.comp hp
  have hf : doubledReflectGauge cut μ =
      (fun (u : GaugeField (N * 2)) e => if e.2 = μ then (u e)⁻¹ else u e) ∘
        (fun (u : GaugeField (N * 2)) e => u (doubledReflectStoredLink cut μ e)) := by
    funext u e
    by_cases h : e.2 = μ <;> simp [doubledReflectGauge, doubledReflectStoredLink, h]
  rw [hf]
  exact hcomp

theorem actual_fermionLinks_doubled_reflection (cut : Paper.Lattice N) (μ : Fin 4)
    (U : GaugeField (N * 2)) :
    fermionLinks (doubledReflectGauge cut μ U) = reflectGauge cut μ (fermionLinks U) := by
  funext ⟨x, i⟩
  by_cases h : i = μ
  · subst i
    have hstep1 : doubledReflectSite cut μ (fineSite x + unitStep μ) =
        fineSite (reflectSite cut μ x) - unitStep μ := by
      rw [doubledReflectSite_step, if_pos rfl, doubledReflectSite_fineSite]
    have hstep2 : doubledReflectSite cut μ (fineSite x + unitStep μ + unitStep μ) =
        fineSite (reflectSite cut μ (x + unitStep μ)) := by
      have hf : fineSite x + unitStep μ + unitStep μ = fineSite (x + unitStep μ) := by
        funext j
        by_cases kj : j = μ
        · subst j
          rw [Pi.add_apply, Pi.add_apply, fineSite_double, fineSite_double]
          have hu : (unitStep μ : Paper.Lattice (N * 2)) μ = 1 := by simp [unitStep]
          have huc : (x + (unitStep μ : Paper.Lattice N)) μ = x μ + 1 := by simp [unitStep]
          rw [hu, huc, map_add, doubleCoord_one]; ring
        · rw [Pi.add_apply, Pi.add_apply, fineSite_double, fineSite_double]
          have hu : (unitStep μ : Paper.Lattice (N * 2)) j = 0 := by simp [unitStep, kj]; rfl
          have huc : (x + (unitStep μ : Paper.Lattice N)) j = x j := by simp [unitStep, kj]
          rw [hu, huc, add_zero, add_zero]
      rw [hf, doubledReflectSite_fineSite]
    have hmid : fineSite (reflectSite cut μ (x + unitStep μ)) + unitStep μ =
        fineSite (reflectSite cut μ x) - unitStep μ := by
      have hr : reflectSite cut μ (x + unitStep μ) = reflectSite cut μ x - unitStep μ := by
        rw [reflectSite_shift, if_pos rfl]
      rw [hr]
      funext j
      by_cases kj : j = μ
      · subst j
        rw [Pi.add_apply, Pi.sub_apply, fineSite_double, fineSite_double]
        have hu : (unitStep μ : Paper.Lattice (N * 2)) μ = 1 := by simp [unitStep]
        have huc : (reflectSite cut μ x - (unitStep μ : Paper.Lattice N)) μ =
            reflectSite cut μ x μ - 1 := by
          simp [unitStep]
        rw [hu, huc, map_sub, doubleCoord_one]; ring
      · rw [Pi.add_apply, Pi.sub_apply, fineSite_double, fineSite_double]
        have hu : (unitStep μ : Paper.Lattice (N * 2)) j = 0 := by simp [unitStep, kj]; rfl
        have huc : (reflectSite cut μ x - (unitStep μ : Paper.Lattice N)) j =
            reflectSite cut μ x j := by simp [unitStep, kj]
        rw [hu, huc, add_zero, sub_zero]
    unfold fermionLinks doubledReflectGauge reflectGauge
    simp only [if_true]
    rw [hstep1, hstep2, hmid, _root_.mul_inv_rev]
  · have hstep : doubledReflectSite cut μ (fineSite x + unitStep i) =
        fineSite (reflectSite cut μ x) + unitStep i := by
      rw [doubledReflectSite_step, if_neg h, doubledReflectSite_fineSite]
    unfold fermionLinks doubledReflectGauge reflectGauge
    simp only [if_neg h]
    rw [doubledReflectSite_fineSite, hstep]

/-! ## 4. Exact Wilson weight + cutoff reflection invariance -/

private theorem doubled_reflect_plaquette_tangent (cut : Paper.Lattice N) (μ i j : Fin 4)
    (hi : i ≠ μ) (hj : j ≠ μ) (U : GaugeField (N * 2)) (x : Paper.Lattice (N * 2)) :
    plaquette (doubledReflectGauge cut μ U) x i j =
      plaquette U (doubledReflectSite cut μ x) i j := by
  have h1 : doubledReflectSite cut μ (x + unitStep i) = doubledReflectSite cut μ x + unitStep i := by
    rw [doubledReflectSite_step, if_neg hi]
  have h2 : doubledReflectSite cut μ (x + unitStep j) = doubledReflectSite cut μ x + unitStep j := by
    rw [doubledReflectSite_step, if_neg hj]
  simp only [plaquette, doubledReflectGauge, if_neg hi, if_neg hj, h1, h2]

private theorem doubled_reflect_plaquette_first (cut : Paper.Lattice N) (i j : Fin 4)
    (h : i ≠ j) (U : GaugeField (N * 2)) (x : Paper.Lattice (N * 2)) :
    let y := doubledReflectSite cut i (x + unitStep i)
    plaquette (doubledReflectGauge cut i U) x i j =
      (U (y, i))⁻¹ * (plaquette U y i j)⁻¹ * U (y, i) := by
  dsimp only
  let y := doubledReflectSite cut i (x + unitStep i)
  have hx : doubledReflectSite cut i x = y + unitStep i := by
    have hs := doubledReflectSite_step cut i i x
    rw [if_pos rfl] at hs
    change y = doubledReflectSite cut i x - unitStep i at hs
    rw [hs, sub_add_cancel]
  have hij : doubledReflectSite cut i (x + unitStep j + unitStep i) = y + unitStep j := by
    rw [add_right_comm x (unitStep j) (unitStep i), doubledReflectSite_step, if_neg h.symm]
  simp only [plaquette, doubledReflectGauge, if_neg h.symm, hx, hij]
  change (U (y, i))⁻¹ * U (y, j) * (U (y + unitStep i, j) * (U (y + unitStep j, i))⁻¹)⁻¹ =
    (U (y, i))⁻¹ * (U (y, i) * U (y + unitStep i, j) * (U (y, j) * U (y + unitStep j, i))⁻¹)⁻¹ * U (y, i)
  group

private theorem doubled_reflect_plaquette_second (cut : Paper.Lattice N) (i j : Fin 4)
    (h : i ≠ j) (U : GaugeField (N * 2)) (x : Paper.Lattice (N * 2)) :
    let y := doubledReflectSite cut j (x + unitStep j)
    plaquette (doubledReflectGauge cut j U) x i j =
      (U (y, j))⁻¹ * (plaquette U y i j)⁻¹ * U (y, j) := by
  dsimp only
  let y := doubledReflectSite cut j (x + unitStep j)
  have hx : doubledReflectSite cut j x = y + unitStep j := by
    have hs := doubledReflectSite_step cut j j x
    rw [if_pos rfl] at hs
    change y = doubledReflectSite cut j x - unitStep j at hs
    rw [hs, sub_add_cancel]
  have hij : doubledReflectSite cut j (x + unitStep i + unitStep j) = y + unitStep i := by
    rw [add_right_comm x (unitStep i) (unitStep j), doubledReflectSite_step, if_neg h]
  simp only [plaquette, doubledReflectGauge, if_neg h, hx, hij]
  change U (y + unitStep j, i) * (U (y + unitStep i, j))⁻¹ * ((U (y, j))⁻¹ * U (y, i))⁻¹ =
    (U (y, j))⁻¹ * (U (y, i) * U (y + unitStep i, j) * (U (y, j) * U (y + unitStep j, i))⁻¹)⁻¹ * U (y, j)
  group

private def reflectedFace (cut : Paper.Lattice N) (μ : Fin 4)
    (e : Paper.Lattice (N * 2) × Fin 4 × Fin 4) : Paper.Lattice (N * 2) × Fin 4 × Fin 4 :=
  (if e.2.1 = μ ∨ e.2.2 = μ then doubledReflectSite cut μ (e.1 + unitStep μ)
    else doubledReflectSite cut μ e.1, e.2)

private theorem reflectedFace_involutive (cut : Paper.Lattice N) (μ : Fin 4) :
    Function.Involutive (reflectedFace cut μ) := by
  rintro ⟨x, i, j⟩
  by_cases h : i = μ ∨ j = μ
  · have hz := doubledReflectSite_step cut μ μ x
    rw [if_pos rfl] at hz
    have hh : doubledReflectSite cut μ (doubledReflectSite cut μ (x + unitStep μ) + unitStep μ) = x := by
      rw [hz, sub_add_cancel, doubledReflectSite_involutive cut μ x]
    simp [reflectedFace, h, hh]
  · simp [reflectedFace, h, doubledReflectSite_involutive cut μ x]

private theorem su2_retrace_inv (g : SU2) : (trace (g⁻¹).val).re = (trace g.val).re := by
  change (trace (star g.val)).re = _
  rw [star_eq_conjTranspose, trace_conjTranspose]
  rfl

private theorem su2_retrace_conj (g k : SU2) : (trace (k * g * k⁻¹).val).re = (trace g.val).re := by
  change (trace (k.val * g.val * (k⁻¹).val)).re = _
  have q : (k⁻¹).val * k.val = 1 := congrArg Subtype.val (inv_mul_cancel k)
  rw [trace_mul_comm, ← mul_assoc, q, one_mul]

private def singleWilsonFactor (β : ℝ) (c : SU2 → ℝ) (g : SU2) : ℝ :=
  Real.exp (β / 2 * (trace g.val).re) * c g

private theorem singleWilsonFactor_conj (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c) (g k : SU2) :
    singleWilsonFactor β c (k * g * k⁻¹) = singleWilsonFactor β c g := by
  obtain ⟨f, _, hf⟩ := hc.smooth
  unfold singleWilsonFactor
  rw [hf, hf, su2_retrace_conj]

private theorem singleWilsonFactor_inv (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c) (g : SU2) :
    singleWilsonFactor β c g⁻¹ = singleWilsonFactor β c g := by
  obtain ⟨f, _, hf⟩ := hc.smooth
  unfold singleWilsonFactor
  rw [hf, hf, su2_retrace_inv]

/-- Exact invariance of `Paper.wilsonWeight` under the cut-aligned doubled reflection. -/
theorem actual_doubled_wilsonWeight_reflection (cut : Paper.Lattice N) (μ : Fin 4)
    (β : ℝ) {c : SU2 → ℝ} (hc : IsCutoff c) (U : GaugeField (N * 2)) :
    wilsonWeight β c (doubledReflectGauge cut μ U) = wilsonWeight β c U := by
  let E : Equiv.Perm (Paper.Lattice (N * 2) × Fin 4 × Fin 4) :=
    ⟨reflectedFace cut μ, reflectedFace cut μ,
      reflectedFace_involutive cut μ, reflectedFace_involutive cut μ⟩
  unfold wilsonWeight
  apply Fintype.prod_equiv E
  rintro ⟨x, i, j⟩
  change (if i < j then singleWilsonFactor β c (plaquette (doubledReflectGauge cut μ U) x i j) else 1) =
    (if i < j then singleWilsonFactor β c (plaquette U (reflectedFace cut μ (x, i, j)).1 i j) else 1)
  by_cases hij : i < j
  · rw [if_pos hij, if_pos hij]
    by_cases hi : i = μ
    · subst i
      rw [doubled_reflect_plaquette_first cut μ j hij.ne]
      simp only [reflectedFace, true_or, if_true]
      have h := singleWilsonFactor_conj β hc
        ((plaquette U (doubledReflectSite cut μ (x + unitStep μ)) μ j)⁻¹)
        ((U (doubledReflectSite cut μ (x + unitStep μ), μ))⁻¹)
      rw [inv_inv] at h
      rw [h, singleWilsonFactor_inv β hc]
    · by_cases hj : j = μ
      · subst j
        rw [doubled_reflect_plaquette_second cut i μ hij.ne]
        simp only [reflectedFace, or_true, if_true]
        have h := singleWilsonFactor_conj β hc
          ((plaquette U (doubledReflectSite cut μ (x + unitStep μ)) i μ)⁻¹)
          ((U (doubledReflectSite cut μ (x + unitStep μ), μ))⁻¹)
        rw [inv_inv] at h
        rw [h, singleWilsonFactor_inv β hc]
      · rw [doubled_reflect_plaquette_tangent cut μ i j hi hj]
        simp [reflectedFace, hi, hj]
  · rw [if_neg hij, if_neg hij]

/-! ## 5. Spin & overlap linear reflection and exact `Paper.expectation` invariance -/

/-- Spin reflection matrix `S_μ = i γ₅ γ_μ`. -/
def reflectionSpin (μ : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ := I • (gammaFive * gamma μ)

theorem reflectionSpin_sq (μ : Fin 4) : reflectionSpin μ * reflectionSpin μ = 1 := by
  unfold reflectionSpin
  have hg : gamma μ * gamma μ = 1 := YM.CF.gammaOne μ
  have hpg : gammaFive * gamma μ = -(gamma μ * gammaFive) := YM.CF.gradingSwap μ
  calc
    (I • (gammaFive * gamma μ)) * (I • (gammaFive * gamma μ))
      = (I * I) • (gammaFive * (gamma μ * gammaFive) * gamma μ) := by
          simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
    _ = (-1 : ℂ) • (-(gammaFive * (gammaFive * gamma μ) * gamma μ)) := by
          have hgp : gamma μ * gammaFive = -(gammaFive * gamma μ) := by rw [hpg, neg_neg]
          rw [I_mul_I, hgp, mul_neg, neg_mul]
    _ = (gammaFive * gammaFive) * (gamma μ * gamma μ) := by
          simp only [smul_neg, neg_smul, one_smul, neg_neg, mul_assoc]
    _ = 1 := by rw [five_sq, hg, mul_one]

theorem reflectionSpin_charge (μ : Fin 4) :
    (reflectionSpin μ)ᵀ * chargeConj * reflectionSpin μ = chargeConj := by
  unfold reflectionSpin
  have hgc : (gamma μ)ᵀ * chargeConj = -(chargeConj * gamma μ) := gamma_charge μ
  have hfc : gammaFive * chargeConj = chargeConj * gammaFive := five_charge
  have hg : gamma μ * gamma μ = 1 := YM.CF.gammaOne μ
  calc
    (I • (gammaFive * gamma μ))ᵀ * chargeConj * (I • (gammaFive * gamma μ))
      = (I * I) • (((gamma μ)ᵀ * gammaFiveᵀ) * chargeConj * (gammaFive * gamma μ)) := by
          simp only [transpose_smul, transpose_mul, smul_mul_assoc, mul_smul_comm, smul_smul]
    _ = (-1 : ℂ) • ((gamma μ)ᵀ * (gammaFive * chargeConj) * gammaFive * gamma μ) := by
          rw [I_mul_I, five_transpose]; simp only [mul_assoc]
    _ = (-1 : ℂ) • (((gamma μ)ᵀ * chargeConj) * (gammaFive * gammaFive) * gamma μ) := by
          rw [hfc]; simp only [mul_assoc]
    _ = (-1 : ℂ) • (-(chargeConj * (gamma μ * gamma μ))) := by
          rw [five_sq, mul_one, hgc, neg_mul]; simp only [mul_assoc]
    _ = chargeConj := by
          rw [hg, mul_one, smul_neg, neg_smul, one_smul, neg_neg]

theorem reflectionSpin_gammaFive (μ : Fin 4) :
    reflectionSpin μ * gammaFive * reflectionSpin μ = -gammaFive := by
  unfold reflectionSpin
  have hg : gamma μ * gamma μ = 1 := YM.CF.gammaOne μ
  have hpg : gammaFive * gamma μ = -(gamma μ * gammaFive) := YM.CF.gradingSwap μ
  have hgp : gamma μ * gammaFive = -(gammaFive * gamma μ) := by rw [hpg, neg_neg]
  calc
    (I • (gammaFive * gamma μ)) * gammaFive * (I • (gammaFive * gamma μ))
      = (I * I) • (gammaFive * (gamma μ * gammaFive) * gammaFive * gamma μ) := by
          simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
    _ = (-1 : ℂ) • (-(gammaFive * gammaFive * gamma μ * gammaFive * gamma μ)) := by
          rw [I_mul_I, hgp]; simp only [mul_neg, neg_mul, mul_assoc]
    _ = gammaFive * gammaFive * (gamma μ * gammaFive) * gamma μ := by
          simp only [smul_neg, neg_smul, one_smul, neg_neg, mul_assoc]
    _ = -(gammaFive * (gamma μ * gamma μ)) := by
          rw [five_sq, one_mul, hgp, neg_mul, mul_assoc]
    _ = -gammaFive := by rw [hg, mul_one]

theorem reflectionSpin_gamma (μ ν : Fin 4) :
    reflectionSpin μ * gamma ν * reflectionSpin μ = if μ = ν then -gamma ν else gamma ν := by
  by_cases h : μ = ν
  · subst ν
    rw [if_pos rfl]
    unfold reflectionSpin
    have hg : gamma μ * gamma μ = 1 := YM.CF.gammaOne μ
    have hpg : gammaFive * gamma μ = -(gamma μ * gammaFive) := YM.CF.gradingSwap μ
    have hgp : gamma μ * gammaFive = -(gammaFive * gamma μ) := by rw [hpg, neg_neg]
    calc
      (I • (gammaFive * gamma μ)) * gamma μ * (I • (gammaFive * gamma μ))
        = (I * I) • (gammaFive * (gamma μ * gamma μ) * gammaFive * gamma μ) := by
            simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
      _ = (-1 : ℂ) • ((gammaFive * gammaFive) * gamma μ) := by
            rw [I_mul_I, hg, mul_one, mul_assoc]
      _ = -gamma μ := by rw [five_sq, one_mul, neg_smul, one_smul]
  · rw [if_neg h]
    have hcom : reflectionSpin μ * gamma ν = gamma ν * reflectionSpin μ := by
      unfold reflectionSpin
      simp only [smul_mul_assoc, mul_smul_comm]
      congr 1
      have hsw : gamma μ * gamma ν = -(gamma ν * gamma μ) := YM.CF.gammaSwap μ ν h
      have hpgν : gammaFive * gamma ν = -(gamma ν * gammaFive) := YM.CF.gradingSwap ν
      calc
        gammaFive * gamma μ * gamma ν
          = gammaFive * (-(gamma ν * gamma μ)) := by rw [mul_assoc, hsw]
        _ = (-(gammaFive * gamma ν)) * gamma μ := by simp only [mul_neg, neg_mul, mul_assoc]
        _ = gamma ν * gammaFive * gamma μ := by rw [hpgν, neg_neg]
        _ = gamma ν * (gammaFive * gamma μ) := by rw [mul_assoc]
    rw [hcom, mul_assoc, reflectionSpin_sq, mul_one]

theorem reflectionSpin_star (μ : Fin 4) : star (reflectionSpin μ) = reflectionSpin μ := by
  unfold reflectionSpin
  change star (I • (YM.CF.grading * YM.CF.gammaOp μ)) = I • (YM.CF.grading * YM.CF.gammaOp μ)
  rw [star_smul, star_mul, (YM.CF.gammaAdj μ).star_eq, YM.CF.gradingAdj.star_eq,
    show star I = -I from Complex.conj_I]
  rw [show YM.CF.gammaOp μ * YM.CF.grading = -(YM.CF.grading * YM.CF.gammaOp μ) from by
    rw [YM.CF.gradingSwap μ, neg_neg]]
  rw [smul_neg, neg_smul, neg_neg]

private theorem adjoint_inv_exact (U : SU2) : adjoint U⁻¹ = star (adjoint U) := by
  have h : adjoint U * adjoint U⁻¹ = 1 := by rw [← adjoint_mul, mul_inv_cancel, adjoint_one]
  calc
    _ = star (adjoint U) * (adjoint U * adjoint U⁻¹) := by
      rw [← mul_assoc, mem_unitaryGroup_iff'.mp (adjoint_unitary U), one_mul]
    _ = _ := by rw [h, mul_one]

private theorem actual_ap_reflected_hop_forward (cut : Paper.Lattice N) (μ i : Fin 4)
    (h : i ≠ μ) (U : GaugeField N) (p q : Component N) :
    hopping cut (reflectGauge cut μ U) i p q =
      hopping cut U i (reflectComponent cut μ p) (reflectComponent cut μ q) := by
  have he : reflectSite cut μ p.1 + unitStep i = reflectSite cut μ q.1 ↔
      p.1 + unitStep i = q.1 := by
    have hs := reflectSite_shift cut μ i p.1
    rw [if_neg h] at hs
    rw [← hs]
    exact (reflectSite_involutive cut μ).injective.eq_iff
  have hs : reflectSite cut μ p.1 i = p.1 i := by simp [reflectSite, h]
  simp only [hopping, Matrix.of_apply, reflectComponent, he, hs, reflectGauge, h, ↓reduceIte]

private theorem actual_ap_reflected_hop_reverse (cut : Paper.Lattice N) (μ : Fin 4)
    (U : GaugeField N) (p q : Component N) :
    hopping cut (reflectGauge cut μ U) μ p q =
      star (hopping cut U μ) (reflectComponent cut μ p) (reflectComponent cut μ q) := by
  have he : reflectSite cut μ q.1 + unitStep μ = reflectSite cut μ p.1 ↔
      p.1 + unitStep μ = q.1 := by
    constructor
    · intro h
      have hh : reflectSite cut μ (q.1 + unitStep μ) = reflectSite cut μ q.1 - unitStep μ := by
        rw [reflectSite_shift, if_pos rfl]
      have hr : reflectSite cut μ (p.1 + unitStep μ) = reflectSite cut μ q.1 := by
        rw [reflectSite_shift, if_pos rfl, ← h]; abel
      exact (reflectSite_involutive cut μ).injective hr
    · intro h
      rw [← h, reflectSite_shift, if_pos rfl]; abel
  rw [Matrix.star_apply]
  unfold hopping
  simp only [Matrix.of_apply, reflectComponent, he]
  by_cases h : p.1 + unitStep μ = q.1
  · rw [if_pos h, if_pos h]
    have hs : reflectSite cut μ q.1 μ = cut μ ↔ p.1 μ = cut μ := by
      rw [← h]
      simpa [reflectSite, unitStep] using cutReflectCoord_next_is_cut_iff (cut μ) (p.1 μ)
    have hg : reflectGauge cut μ U (p.1, μ) = (U (reflectSite cut μ q.1, μ))⁻¹ := by
      simp [reflectGauge, h]
    rw [hg, adjoint_inv_exact, Matrix.star_apply]
    by_cases hc : p.1 μ = cut μ
    · have hr := hs.mpr hc
      by_cases hspin : p.2.1 = q.2.1 <;> simp [hc, hr, hspin, Matrix.one_apply, eq_comm]
    · have hr : ¬reflectSite cut μ q.1 μ = cut μ := fun hh => hc (hs.mp hh)
      by_cases hspin : p.2.1 = q.2.1 <;> simp [hc, hr, hspin, Matrix.one_apply, eq_comm]
  · rw [if_neg h, if_neg h]; simp

private def reflectComponentPerm (cut : Paper.Lattice N) (μ : Fin 4) : Equiv.Perm (Component N) :=
  ⟨reflectComponent cut μ, reflectComponent cut μ,
    reflectComponent_involutive cut μ, reflectComponent_involutive cut μ⟩

private def reflectSitePull (cut : Paper.Lattice N) (μ : Fin 4) : FieldOp N ≃⋆ₐ[ℝ] FieldOp N where
  toRingEquiv := (Matrix.reindexAlgEquiv ℝ ℂ (reflectComponentPerm cut μ)).toRingEquiv
  map_smul' r A := map_smul (Matrix.reindexAlgEquiv ℝ ℂ (reflectComponentPerm cut μ)) r A
  map_star' _ := by ext p q; rfl

private theorem reflectSitePull_spin (cut : Paper.Lattice N) (μ : Fin 4)
    (A : Matrix (Fin 4) (Fin 4) ℂ) :
    reflectSitePull cut μ (onSpin A) = onSpin A := by
  ext p q
  change (onSpin A) (reflectComponent cut μ p) (reflectComponent cut μ q) = _
  have he : reflectSite cut μ p.1 = reflectSite cut μ q.1 ↔ p.1 = q.1 :=
    (reflectSite_involutive cut μ).injective.eq_iff
  simp [reflectComponent, onSpin, he]

private theorem reflectSitePull_hop (cut : Paper.Lattice N) (μ i : Fin 4) (U : GaugeField N) :
    reflectSitePull cut μ (hopping cut U i) =
      if i = μ then star (hopping cut (reflectGauge cut μ U) i)
      else hopping cut (reflectGauge cut μ U) i := by
  by_cases h : i = μ
  · subst i
    rw [if_pos rfl, ← star_star (hopping cut U μ), map_star]
    congr 1; ext p q
    exact (actual_ap_reflected_hop_reverse cut μ U p q).symm
  · rw [if_neg h]
    ext p q
    exact (actual_ap_reflected_hop_forward cut μ i h U p q).symm

private theorem onSpin_star_eq (A : Matrix (Fin 4) (Fin 4) ℂ) :
    star (onSpin (N := N) A) = onSpin (star A) := by
  rw [← spin_is, YM.CF.Lat.spin_adj, spin_is]

private def actualReflectionUnitary (N : ℕ+) (μ : Fin 4) : unitary (FieldOp N) :=
  ⟨onSpin (reflectionSpin μ), by
    rw [mem_unitaryGroup_iff, onSpin_star_eq, reflectionSpin_star,
      spin_mul, reflectionSpin_sq, spin_one]⟩

/-- Star-algebra automorphism implementing the linear cut-preserving reflection on `FieldOp N`. -/
def actualLinearReflection (cut : Paper.Lattice N) (μ : Fin 4) : FieldOp N ≃⋆ₐ[ℝ] FieldOp N :=
  (reflectSitePull cut μ).trans (Unitary.conjStarAlgAut ℝ (FieldOp N) (actualReflectionUnitary N μ))

private theorem actualLinearReflection_apply (cut : Paper.Lattice N) (μ : Fin 4) (A : FieldOp N) :
    actualLinearReflection cut μ A =
      onSpin (reflectionSpin μ) * reflectSitePull cut μ A * onSpin (reflectionSpin μ) := by
  change onSpin (reflectionSpin μ) * reflectSitePull cut μ A *
      star (onSpin (reflectionSpin μ)) = _
  rw [onSpin_star_eq, reflectionSpin_star]

private theorem actualLinearReflection_grading (cut : Paper.Lattice N) (μ : Fin 4) :
    actualLinearReflection cut μ (onSpin gammaFive) = -onSpin gammaFive := by
  rw [actualLinearReflection_apply, reflectSitePull_spin, spin_mul, spin_mul,
    reflectionSpin_gammaFive, spin_neg]

private theorem actualWilson_reflection (cut : Paper.Lattice N) (μ : Fin 4) (U : GaugeField N) :
    actualLinearReflection cut μ (wilson cut U) = wilson cut (reflectGauge cut μ U) := by
  unfold wilson
  simp only [map_add, map_neg, map_one, map_sum, map_sub, map_smul, map_star, map_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hhop := reflectSitePull_hop cut μ i U
  have hA : actualLinearReflection cut μ (hopping cut U i) =
      if i = μ then star (hopping cut (reflectGauge cut μ U) i)
      else hopping cut (reflectGauge cut μ U) i := by
    rw [actualLinearReflection_apply, hhop]
    by_cases h : i = μ
    · rw [if_pos h, spin_hop_star, mul_assoc, spin_mul, reflectionSpin_sq, spin_one, mul_one]
    · rw [if_neg h, spin_hop, mul_assoc, spin_mul, reflectionSpin_sq, spin_one, mul_one]
  have hS : actualLinearReflection cut μ (onSpin (gamma i)) =
      if i = μ then -onSpin (gamma i) else onSpin (gamma i) := by
    rw [actualLinearReflection_apply, reflectSitePull_spin, spin_mul, spin_mul,
      reflectionSpin_gamma]
    by_cases h : i = μ
    · subst h; simp [spin_neg]
    · simp [h, Ne.symm h]
  rw [hA, hS]
  by_cases h : i = μ
  · simp only [if_pos h, star_star]
    congr 1
    · rw [add_comm]
    · rw [neg_mul, smul_sub, mul_sub, neg_sub, smul_sub, mul_sub]
  · simp only [if_neg h]

private theorem actualHermitianWilson_reflection (cut : Paper.Lattice N) (μ : Fin 4)
    (U : GaugeField N) :
    actualLinearReflection cut μ (hermitianWilson cut U) =
      -hermitianWilson cut (reflectGauge cut μ U) := by
  unfold hermitianWilson
  rw [map_mul, actualLinearReflection_grading, actualWilson_reflection, neg_mul]

section OverlapReflect
attribute [local instance] YM.CF.opCStarAlgebra

private theorem finite_hermitian_sign_neg (A : FieldOp N) (hA : IsSelfAdjoint A) :
    cfc Real.sign (-A) = -cfc Real.sign A := by
  have hcont : ContinuousOn Real.sign ((-·) '' spectrum ℝ A) :=
    (A.finite_real_spectrum.image (fun x : ℝ => -x)).continuousOn _
  calc
    _ = cfc (fun x : ℝ => Real.sign (-x)) A := (cfc_comp_neg Real.sign A hcont hA).symm
    _ = _ := by simp only [Real.sign_neg, cfc_neg]

/-- Exact covariance of `Paper.overlap` under the cut-preserving linear reflection. -/
theorem actualOverlap_reflection (cut : Paper.Lattice N) (μ : Fin 4) (U : GaugeField N)
    (hU : Regular U) :
    actualLinearReflection cut μ (overlap cut U) = overlap cut (reflectGauge cut μ U) := by
  let F := actualLinearReflection cut μ
  let A := hermitianWilson cut U
  let B := hermitianWilson cut (reflectGauge cut μ U)
  have hA : IsSelfAdjoint A := Matrix.isHermitian_iff_isSelfAdjoint.mp (step02 cut U hU).1
  have hFa : IsSelfAdjoint (F A) := by rw [isSelfAdjoint_iff, ← map_star, hA.star_eq]
  have hAB : F A = -B := actualHermitianWilson_reflection cut μ U
  have hB : IsSelfAdjoint B := by
    have hc := hFa; rw [hAB, isSelfAdjoint_iff, star_neg, neg_inj] at hc; exact hc
  have hcontinuous : Continuous F := F.toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  have hsign : F (cfc Real.sign A) = cfc Real.sign (F A) :=
    F.toStarAlgHom.map_cfc Real.sign A (A.finite_real_spectrum.continuousOn _) hcontinuous hA hFa
  change F ((1 / 2 : ℝ) • (1 + onSpin gammaFive * cfc Real.sign A)) =
    (1 / 2 : ℝ) • (1 + onSpin gammaFive * cfc Real.sign B)
  rw [map_smul, map_add, map_one, map_mul, actualLinearReflection_grading cut μ,
    hsign, hAB, finite_hermitian_sign_neg B hB, neg_mul_neg]

end OverlapReflect

/-- Permutation matrix of `reflectComponent cut μ`. -/
def reflectPermutationMatrix (cut : Paper.Lattice N) (μ : Fin 4) : FieldOp N :=
  Matrix.of fun p q => if reflectComponent cut μ p = q then 1 else 0

private theorem reflectPermutationMatrix_transpose (cut : Paper.Lattice N) (μ : Fin 4) :
    (reflectPermutationMatrix cut μ)ᵀ = reflectPermutationMatrix cut μ := by
  ext p q
  simp only [Matrix.transpose_apply, reflectPermutationMatrix, Matrix.of_apply]
  have h : reflectComponent cut μ q = p ↔ reflectComponent cut μ p = q := by
    constructor <;> (intro e; rw [← e, reflectComponent_involutive])
  simp [h]

private theorem reflectPermutationMatrix_conj (cut : Paper.Lattice N) (μ : Fin 4) (A : FieldOp N) :
    reflectPermutationMatrix cut μ * A * reflectPermutationMatrix cut μ =
      reflectSitePull cut μ A := by
  classical
  ext p q
  have hL : (reflectPermutationMatrix cut μ * A) p = A (reflectComponent cut μ p) := by
    funext r
    rw [Matrix.mul_apply, Finset.sum_eq_single (reflectComponent cut μ p)]
    · simp [reflectPermutationMatrix]
    · intro j _ hn; simp [reflectPermutationMatrix, Ne.symm hn]
    · simp
  rw [Matrix.mul_apply, Finset.sum_eq_single (reflectComponent cut μ q)]
  · change (reflectPermutationMatrix cut μ * A) p (reflectComponent cut μ q) * _ = _
    rw [hL]
    have hq : reflectComponent cut μ (reflectComponent cut μ q) = q :=
      reflectComponent_involutive cut μ q
    simp [reflectPermutationMatrix, hq]; rfl
  · intro j _ hn
    have hne : reflectComponent cut μ j ≠ q := fun e =>
      hn (by rw [← e, reflectComponent_involutive])
    simp [reflectPermutationMatrix, hne]
  · simp

private theorem reflectPermutationMatrix_square (cut : Paper.Lattice N) (μ : Fin 4) :
    reflectPermutationMatrix cut μ * reflectPermutationMatrix cut μ = 1 := by
  have h := reflectPermutationMatrix_conj cut μ (1 : FieldOp N)
  rw [mul_one, map_one] at h
  exact h

private theorem reflectPermutationMatrix_charge (cut : Paper.Lattice N) (μ : Fin 4) :
    (reflectPermutationMatrix cut μ)ᵀ * onSpin chargeConj * reflectPermutationMatrix cut μ =
      onSpin chargeConj := by
  rw [reflectPermutationMatrix_transpose, reflectPermutationMatrix_conj, reflectSitePull_spin]

private theorem reflectPermutationMatrix_det (cut : Paper.Lattice N) (μ : Fin 4) :
    det (reflectPermutationMatrix cut μ) = 1 := by
  have hp := pfaffian_congr (pairs N) (onSpin chargeConj) (reflectPermutationMatrix cut μ)
  rw [reflectPermutationMatrix_charge] at hp
  have hz : (det (reflectPermutationMatrix cut μ) - 1) *
      pfaffian (pairs N) (onSpin chargeConj) = 0 := by linear_combination -hp
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right charge_ne)

/-- Source-frame matrix implementing the cut-preserving linear reflection on Grassmann variables. -/
def reflectionSourceFrame (cut : Paper.Lattice N) (μ : Fin 4) : FieldOp N :=
  reflectPermutationMatrix cut μ * onSpin (reflectionSpin μ)

theorem reflectionSourceFrame_det (cut : Paper.Lattice N) (μ : Fin 4) :
    det (reflectionSourceFrame cut μ) = 1 := by
  unfold reflectionSourceFrame
  have hRC : (onSpin (N := N) (reflectionSpin μ))ᵀ * onSpin chargeConj *
      onSpin (reflectionSpin μ) = onSpin chargeConj := by
    rw [spin_transpose, spin_mul, spin_mul, reflectionSpin_charge]
  have hp := pfaffian_congr (pairs N) (onSpin chargeConj) (onSpin (N := N) (reflectionSpin μ))
  rw [hRC] at hp
  have hz : (det (onSpin (N := N) (reflectionSpin μ)) - 1) *
      pfaffian (pairs N) (onSpin chargeConj) = 0 := by linear_combination -hp
  have hs : det (onSpin (N := N) (reflectionSpin μ)) = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right charge_ne)
  rw [det_mul, reflectPermutationMatrix_det, hs, mul_one]

theorem reflectionSourceFrame_square (cut : Paper.Lattice N) (μ : Fin 4) :
    reflectionSourceFrame cut μ * reflectionSourceFrame cut μ = 1 := by
  unfold reflectionSourceFrame
  have hcom : onSpin (N := N) (reflectionSpin μ) * reflectPermutationMatrix cut μ =
      reflectPermutationMatrix cut μ * onSpin (reflectionSpin μ) := by
    have h := reflectPermutationMatrix_conj cut μ (onSpin (reflectionSpin μ))
    rw [reflectSitePull_spin] at h
    calc
      onSpin (reflectionSpin μ) * reflectPermutationMatrix cut μ
        = (reflectPermutationMatrix cut μ * onSpin (reflectionSpin μ) *
            reflectPermutationMatrix cut μ) * reflectPermutationMatrix cut μ := by rw [h]
      _ = reflectPermutationMatrix cut μ * onSpin (reflectionSpin μ) *
            (reflectPermutationMatrix cut μ * reflectPermutationMatrix cut μ) := by noncomm_ring
      _ = reflectPermutationMatrix cut μ * onSpin (reflectionSpin μ) := by
            rw [reflectPermutationMatrix_square, mul_one]
  calc
    (reflectPermutationMatrix cut μ * onSpin (reflectionSpin μ)) *
        (reflectPermutationMatrix cut μ * onSpin (reflectionSpin μ))
      = reflectPermutationMatrix cut μ *
          (onSpin (reflectionSpin μ) * reflectPermutationMatrix cut μ) *
          onSpin (reflectionSpin μ) := by noncomm_ring
    _ = (reflectPermutationMatrix cut μ * reflectPermutationMatrix cut μ) *
          (onSpin (reflectionSpin μ) * onSpin (reflectionSpin μ)) := by
          rw [hcom]; noncomm_ring
    _ = 1 := by rw [reflectPermutationMatrix_square, spin_mul, reflectionSpin_sq, spin_one, mul_one]

private theorem reflection_charge_operator_congr (cut : Paper.Lattice N) (μ : Fin 4)
    (A : FieldOp N) :
    onSpin chargeConj * actualLinearReflection cut μ A =
      (reflectionSourceFrame cut μ)ᵀ * (onSpin chargeConj * A) * reflectionSourceFrame cut μ := by
  let S : FieldOp N := onSpin (reflectionSpin μ)
  let P : FieldOp N := reflectPermutationMatrix cut μ
  let C : FieldOp N := onSpin chargeConj
  have hS2 : S * S = 1 := by rw [spin_mul, reflectionSpin_sq, spin_one]
  have hSC : Sᵀ * C * S = C := by rw [spin_transpose, spin_mul, spin_mul, reflectionSpin_charge]
  have hP2 : P * P = 1 := reflectPermutationMatrix_square cut μ
  have hPC : Pᵀ * C * P = C := reflectPermutationMatrix_charge cut μ
  have hCS : C * S = Sᵀ * C := by
    calc C * S = (Sᵀ * C * S) * S := by rw [hSC]
      _ = Sᵀ * C := by rw [mul_assoc, hS2, mul_one]
  have hCP : C * P = Pᵀ * C := by
    calc C * P = (Pᵀ * C * P) * P := by rw [hPC]
      _ = Pᵀ * C := by rw [mul_assoc, hP2, mul_one]
  rw [actualLinearReflection_apply, ← reflectPermutationMatrix_conj]
  change C * (S * (P * A * P) * S) = (P * S)ᵀ * (C * A) * (P * S)
  rw [transpose_mul]
  calc
    C * (S * (P * A * P) * S) = (C * S) * P * A * P * S := by noncomm_ring
    _ = (Sᵀ * C) * P * A * P * S := by rw [hCS]
    _ = Sᵀ * (C * P) * A * P * S := by noncomm_ring
    _ = Sᵀ * (Pᵀ * C) * A * P * S := by rw [hCP]
    _ = (Sᵀ * Pᵀ) * (C * A) * (P * S) := by noncomm_ring

/-- Cut-preserving linear reflection action on literal `Paper.Target` observables. -/
def reflectObs (μ : Fin 4) (O : Observable N) : Observable N := fun U =>
  subst (reflectionSourceFrame (opposite N) μ) (O (doubledReflectGauge (opposite N) μ U))

theorem reflectObs_involutive (μ : Fin 4) (O : Observable N) :
    reflectObs μ (reflectObs μ O) = O := by
  funext U
  unfold reflectObs
  rw [doubledReflectGauge_involutive, subst_comp, reflectionSourceFrame_square, subst_one]

/-- Exact weighted reflection integral for any reflection-invariant gauge weight and kernel. -/
theorem actual_weighted_reflection_integral (cut : Paper.Lattice N) (μ : Fin 4) (w : Weight N)
    (hw : ∀ U, w.density (doubledReflectGauge cut μ U) = w.density U)
    (K : GaugeField N → Grassmann N → ℂ)
    (hk : ∀ U, Regular U → ∀ A,
      K (reflectGauge cut μ U) (subst (reflectionSourceFrame cut μ) A) = K U A)
    (O : Observable N) :
    (∫ U, (w.density U : ℂ) * K (fermionLinks U)
      (subst (reflectionSourceFrame cut μ) (O (doubledReflectGauge cut μ U)))
        ∂gaugeMeasure (N * 2)) =
      ∫ U, (w.density U : ℂ) * K (fermionLinks U) (O U) ∂gaugeMeasure (N * 2) := by
  let F : GaugeField (N * 2) → ℂ := fun U => (w.density U : ℂ) * K (fermionLinks U)
      (subst (reflectionSourceFrame cut μ) (O (doubledReflectGauge cut μ U)))
  have hmp := actual_doubled_reflect_Haar cut μ
  let e : GaugeField (N * 2) ≃ᵐ GaugeField (N * 2) :=
    { toEquiv := ⟨doubledReflectGauge cut μ, doubledReflectGauge cut μ,
        doubledReflectGauge_involutive cut μ, doubledReflectGauge_involutive cut μ⟩
      measurable_toFun := hmp.measurable
      measurable_invFun := hmp.measurable }
  calc
    _ = ∫ U, F (doubledReflectGauge cut μ U) ∂gaugeMeasure (N * 2) :=
      (hmp.integral_comp e.measurableEmbedding F).symm
    _ = _ := by
      apply integral_congr_ae
      apply ae_of_all
      intro U
      dsimp only [F]
      rw [hw, doubledReflectGauge_involutive cut μ U]
      by_cases h0 : w.density U = 0
      · simp [h0]
      · rw [actual_fermionLinks_doubled_reflection, hk _ (w.regular U h0)]

/-- Exact invariance of `Paper.latticeIntegral` under the cut-preserving linear reflection. -/
theorem actual_latticeIntegral_linear_reflection (μ : Fin 4) (β : ℝ)
    {c : SU2 → ℝ} (hc : IsCutoff c) (O : Observable N) :
    latticeIntegral β c (reflectObs μ O) = latticeIntegral β c O := by
  let w := wilsonFamily N β hc
  have hw : ∀ U, w.density (doubledReflectGauge (opposite N) μ U) = w.density U :=
    actual_doubled_wilsonWeight_reflection (opposite N) μ β hc
  exact actual_weighted_reflection_integral (opposite N) μ w hw
    (fun U A => berezinOn (gaussianOn (onSpin chargeConj * overlap (opposite N) U) * A))
    (fun U hreg A => by
      have hcongr := reflection_charge_operator_congr (opposite N) μ (overlap (opposite N) U)
      rw [actualOverlap_reflection (opposite N) μ U hreg] at hcongr
      exact berezin_change hcongr.symm (reflectionSourceFrame_det (opposite N) μ) A) O

/-- Exact invariance of `Paper.expectation` under the cut-preserving linear reflection. -/
theorem actual_expectation_linear_reflection (μ : Fin 4) (β : ℝ)
    {c : SU2 → ℝ} (hc : IsCutoff c) (O : Observable N) :
    expectation β c (reflectObs μ O) = expectation β c O := by
  unfold expectation
  rw [actual_latticeIntegral_linear_reflection μ β hc O]

end TargetActualBoard
