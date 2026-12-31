import TargetProductPeriods.CenterGrid
import TargetCellBounds.Canonical
import TargetCellBounds.CommonBoard
import TargetCellBounds.SelectRows

/-! # Exact geometry bridge between `TargetProductPeriods.centered_grid` and `TargetCellBounds`

Instantiates `TargetCellBounds.Grid`, `CanPlace`, `Placeable`, and `CenteredRows` directly on the
literal `TargetProductPeriods.centered_grid` lattice (`tiledSize B M`, `fixedSpacing d`), proving:
1. For **arbitrary** `M : ℕ → ℕ → ℕ+` with `M p n → ∞`, every row `p` with `2 * b ≤ d p` carries
   an exact `Grid (P.cell p) b` using the literal lattice spacing `h n = fixedSpacing d (tiledSize B M) p n`,
   `H = 1`, `m n = (M p n : ℕ) * B`, and exact lattice size `N.val = 2 * H * m n`.
2. For **multi-cell** grids `M p n = H_row p * K p n` with arbitrary growing `H_row : ℕ → ℕ+`
   satisfying `2 * (H_row p : ℝ) * b ≤ d p`, every row carries an exact `Grid (P.cell p) b` with
   `2 * H_row p` cells per axis, cell width `d p / (2 * H_row p) ≥ b`, and exact lattice size
   `N.val = 2 * H_row p * (K p n * B)`.
3. For any compact `D : Box k`, `can_place` instantiates `Placeable` on `centered_grid` with
   the literal lattice spacing, compatible with `TorusReflection.reflectSite_shiftedCellOf`. -/

set_option autoImplicit false
noncomputable section

namespace TargetActualBoard
open Filter Topology Set Paper TargetReconstruction.Cells TargetReconstruction.UniformOrder

/-! ## 1. Exact `Grid` on `centered_grid` with arbitrary `M` (`H = 1`) -/

/-- Exact divisibility of `tiledSize B M p n` into `2 * 1 * (M p n * B)`. -/
theorem tiledSize_eq_two_mul (B : ℕ+) (M : ℕ → ℕ → ℕ+) (p n : ℕ) :
    (tiledSize B M p n : ℕ) = 2 * 1 * ((M p n : ℕ) * (B : ℕ)) := by
  simp only [tiledSize, PNat.mul_coe, PNat.val_ofNat]
  ring

/-- Exact physical cell side on `centered_grid` for `H = 1`: `(M p n * B) * a p n = d p / 2`. -/
theorem centeredGrid_half_length (B : ℕ+) (d : ℕ → ℝ) (M : ℕ → ℕ → ℕ+) (p n : ℕ) :
    (((M p n : ℕ) * (B : ℕ) : ℕ) : ℝ) * fixedSpacing d (tiledSize B M) p n = d p / 2 := by
  have hM : (0 : ℝ) < (M p n : ℝ) := by positivity
  have hB : (0 : ℝ) < (B : ℝ) := by positivity
  unfold fixedSpacing tiledSize
  simp only [PNat.mul_coe, PNat.val_ofNat, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [hM.ne', hB.ne']

/-- Exact `TargetCellBounds.Grid (P.cell p) b` on any `centered_grid` row with `2 * b ≤ d p`,
using the literal lattice spacing `h n = fixedSpacing d (tiledSize B M) p n`. -/
def centeredGrid_unitCellGrid {c : SU2 → ℝ} {B : ℕ+} {d : ℕ → ℝ} {M : ℕ → ℕ → ℕ+}
    {β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    (P : Path c (tiledSize B M) (fixedSpacing d (tiledSize B M)) β Z)
    {b : ℝ} {p : ℕ} (hdp : 2 * b ≤ d p) :
    Grid (P.cell p) b where
  m n := (M p n : ℕ) * (B : ℕ)
  H _ := 1
  h n := fixedSpacing d (tiledSize B M) p n
  d := d p / 2
  positive n := P.positive p n
  width := by linarith
  many n := ⟨Nat.mul_ne_zero (M p n).pos.ne' B.pos.ne'⟩
  cells _ := ⟨one_ne_zero⟩
  shrinking := P.spacing p
  side := by
    have heq : (fun n => (((M p n : ℕ) * (B : ℕ) : ℕ) : ℝ) *
        fixedSpacing d (tiledSize B M) p n) = fun _ => d p / 2 :=
      funext (centeredGrid_half_length B d M p)
    rw [heq]
    exact tendsto_const_nhds
  compatible := Eventually.of_forall fun n => by
    rw [centeredGrid_half_length]
    unfold lengthOf Path.cell
    dsimp only
    rw [fixed_length]
    ring

/-! ## 2. Exact multi-cell `Grid` on `centered_grid` with `M p n = H_row p * K p n` -/

/-- Factorized `M` with explicit half-cell count `H_row p` per axis. -/
def multiCellFactor (H_row : ℕ → ℕ+) (K : ℕ → ℕ → ℕ+) (p n : ℕ) : ℕ+ :=
  H_row p * K p n

theorem multiCellFactor_growth (H_row : ℕ → ℕ+) {K : ℕ → ℕ → ℕ+}
    (hK : ∀ p, Tendsto (fun n => (K p n : ℝ)) atTop atTop) (p : ℕ) :
    Tendsto (fun n => (multiCellFactor H_row K p n : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono _ (hK p)
  intro n
  have hH : (1 : ℝ) ≤ (H_row p : ℝ) := by exact_mod_cast (H_row p).pos
  simp only [multiCellFactor, PNat.mul_coe, Nat.cast_mul]
  exact le_mul_of_one_le_left (by positivity) hH

/-- Exact divisibility `N.val = 2 * H_row p * (K p n * B)` for `multiCellFactor`. -/
theorem tiledSize_multiCell_eq (B : ℕ+) (H_row : ℕ → ℕ+) (K : ℕ → ℕ → ℕ+) (p n : ℕ) :
    (tiledSize B (multiCellFactor H_row K) p n : ℕ) =
      2 * (H_row p : ℕ) * ((K p n : ℕ) * (B : ℕ)) := by
  simp only [tiledSize, multiCellFactor, PNat.mul_coe, PNat.val_ofNat]
  ring

/-- Exact physical cell side for `multiCellFactor`: `(K p n * B) * a p n = d p / (2 * H_row p)`. -/
theorem centeredGrid_multiCell_side (B : ℕ+) (d : ℕ → ℝ) (H_row : ℕ → ℕ+)
    (K : ℕ → ℕ → ℕ+) (p n : ℕ) :
    (((K p n : ℕ) * (B : ℕ) : ℕ) : ℝ) *
        fixedSpacing d (tiledSize B (multiCellFactor H_row K)) p n =
      d p / (2 * (H_row p : ℝ)) := by
  have hH : (0 : ℝ) < (H_row p : ℝ) := by positivity
  have hK : (0 : ℝ) < (K p n : ℝ) := by positivity
  have hB : (0 : ℝ) < (B : ℝ) := by positivity
  unfold fixedSpacing tiledSize multiCellFactor
  simp only [PNat.mul_coe, PNat.val_ofNat, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [hH.ne', hK.ne', hB.ne']

/-- Exact multi-cell `TargetCellBounds.Grid (P.cell p) b` with `2 * H_row p` cells per axis,
using the literal lattice spacing `fixedSpacing d (tiledSize B (multiCellFactor H_row K)) p n`. -/
def centeredGrid_multiCellGrid {c : SU2 → ℝ} {B : ℕ+} {d : ℕ → ℝ}
    {H_row : ℕ → ℕ+} {K : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ}
    {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    (P : Path c (tiledSize B (multiCellFactor H_row K))
      (fixedSpacing d (tiledSize B (multiCellFactor H_row K))) β Z)
    {b : ℝ} {p : ℕ} (hdp : 2 * (H_row p : ℝ) * b ≤ d p) :
    Grid (P.cell p) b where
  m n := (K p n : ℕ) * (B : ℕ)
  H _ := (H_row p : ℕ)
  h n := fixedSpacing d (tiledSize B (multiCellFactor H_row K)) p n
  d := d p / (2 * (H_row p : ℝ))
  positive n := P.positive p n
  width := by
    have hpos : (0 : ℝ) < 2 * (H_row p : ℝ) := by positivity
    rw [le_div_iff₀ hpos]
    linarith
  many n := ⟨Nat.mul_ne_zero (K p n).pos.ne' B.pos.ne'⟩
  cells _ := ⟨(H_row p).pos.ne'⟩
  shrinking := P.spacing p
  side := by
    have heq : (fun n => (((K p n : ℕ) * (B : ℕ) : ℕ) : ℝ) *
        fixedSpacing d (tiledSize B (multiCellFactor H_row K)) p n) =
        fun _ => d p / (2 * (H_row p : ℝ)) :=
      funext (centeredGrid_multiCell_side B d H_row K p)
    rw [heq]
    exact tendsto_const_nhds
  compatible := Eventually.of_forall fun n => by
    rw [centeredGrid_multiCell_side]
    change 2 * (H_row p : ℝ) * (d p / (2 * (H_row p : ℝ))) =
      (tiledSize B (multiCellFactor H_row K) p n : ℝ) *
        fixedSpacing d (tiledSize B (multiCellFactor H_row K)) p n
    have hpos : (2 : ℝ) * (H_row p : ℝ) ≠ 0 := by positivity
    rw [mul_div_cancel₀ _ hpos, fixed_length]

/-- Canonical growing half-cell count `H_row p = max 1 ⌊d p / (2 * b)⌋₊`:
satisfies `2 * H_row p * b ≤ d p` whenever `2 * b ≤ d p`, and diverges to `∞` as `d p → ∞`. -/
def canonicalHalfCells (d : ℕ → ℝ) (b : ℝ) (p : ℕ) : ℕ+ :=
  ⟨max 1 ⌊d p / (2 * b)⌋₊, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩

theorem canonicalHalfCells_bound {d : ℕ → ℝ} {b : ℝ} (hb : 0 < b) {p : ℕ}
    (hdp : 2 * b ≤ d p) :
    2 * (canonicalHalfCells d b p : ℝ) * b ≤ d p := by
  have h2b : 0 < 2 * b := by linarith
  have h1 : (1 : ℝ) ≤ d p / (2 * b) := (one_le_div h2b).mpr hdp
  have hfl : 1 ≤ ⌊d p / (2 * b)⌋₊ := Nat.le_floor (by exact_mod_cast h1)
  have hmax : (canonicalHalfCells d b p : ℕ) = ⌊d p / (2 * b)⌋₊ := max_eq_right hfl
  rw [hmax]
  have hle : (⌊d p / (2 * b)⌋₊ : ℝ) ≤ d p / (2 * b) := Nat.floor_le (by positivity)
  have := (le_div_iff₀ h2b).mp hle
  linarith

theorem canonicalHalfCells_tendsto {d : ℕ → ℝ} {b : ℝ} (hb : 0 < b)
    (hd : Tendsto d atTop atTop) :
    Tendsto (fun p => (canonicalHalfCells d b p : ℝ)) atTop atTop := by
  have h2b : 0 < 2 * b := by linarith
  have hdiv : Tendsto (fun p => d p / (2 * b)) atTop atTop :=
    hd.atTop_div_const h2b
  rw [tendsto_atTop_atTop] at hdiv ⊢
  intro R
  obtain ⟨N₀, hN₀⟩ := hdiv (max R 0 + 1)
  refine ⟨N₀, fun p hp => ?_⟩
  have hge : max R 0 + 1 ≤ d p / (2 * b) := hN₀ p hp
  have hfl : (⌊d p / (2 * b)⌋₊ : ℝ) ≤ (canonicalHalfCells d b p : ℝ) := by
    exact_mod_cast le_max_right 1 ⌊d p / (2 * b)⌋₊
  have hlt : d p / (2 * b) - 1 < (⌊d p / (2 * b)⌋₊ : ℝ) := Nat.sub_one_lt_floor _
  linarith [le_max_left R 0]

/-! ## 3. Eventual `Grid` and `CanPlace` instantiation on `centered_grid` -/

/-- On any `centered_grid` path with `d → ∞`, every threshold `b > 0` admits an explicit
`Grid (P.cell p) b` for eventually all rows `p`, and every compact `D : Box k` becomes
`Placeable` on the literal lattice spacing along eventually all rows `p`. -/
theorem centeredGrid_eventually_placeable {k : ℕ} {c : SU2 → ℝ} {B : ℕ+}
    {d : ℕ → ℝ} {M : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ}
    {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    (P : Path c (tiledSize B M) (fixedSpacing d (tiledSize B M)) β Z)
    (hd : Tendsto d atTop atTop) {D : Box k} (hD : ∀ i, IsCompact (D i)) :
    ∃ b : ℝ, 0 < b ∧ CanPlace b D ∧
      ∀ᶠ p in atTop,
        ∃ g : Grid (P.cell p) b,
          (∀ n, g.h n = fixedSpacing d (tiledSize B M) p n) ∧
          (∀ n, (tiledSize B M p n : ℕ) = 2 * g.H n * g.m n) ∧
          (∀ᶠ n in atTop, Placeable (g.m n) (g.h n) D) := by
  obtain ⟨b, hb, hp⟩ := can_place hD
  refine ⟨b, hb, hp, ?_⟩
  filter_upwards [hd.eventually_ge_atTop (2 * b)] with p hdp
  let g := centeredGrid_unitCellGrid P hdp
  exact ⟨g, fun _ => rfl, fun n => tiledSize_eq_two_mul B M p n, hp (P.cell p) g⟩

/-- Multi-cell version: on `M p n = canonicalHalfCells d b p * K p n`, we obtain growing
multi-cell boards `H_row p → ∞` with literal lattice spacing `g.h n = a p n`, exact
`N.val = 2 * g.H n * g.m n`, and `Placeable` on every compact `D : Box k`. -/
theorem centeredGrid_multiCell_eventually_placeable {k : ℕ} {B : ℕ+}
    {d : ℕ → ℝ} (hd_pos : ∀ p, 0 < d p) (hd : Tendsto d atTop atTop)
    {K : ℕ → ℕ → ℕ+} (hK : ∀ p, Tendsto (fun n => (K p n : ℝ)) atTop atTop)
    {β : ℕ → ℕ → ℝ} (hβ : ∀ p, Tendsto (β p) atTop atTop)
    {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
    (hZ : ∀ p n l l', ¬ (l.fermionic ↔ l'.fermionic) → Z p n l l' = 0)
    {c : SU2 → ℝ} (hc : IsCutoff c) {D : Box k} (hD : ∀ i, IsCompact (D i)) :
    ∃ b : ℝ, 0 < b ∧ CanPlace b D ∧
      let H_row := canonicalHalfCells d b
      let M := multiCellFactor H_row K
      let P : Path c (tiledSize B M) (fixedSpacing d (tiledSize B M)) β Z :=
        fixed_path hc hd_pos hd (tiled_growth B (multiCellFactor_growth H_row hK)) hβ hZ
      Tendsto (fun p => (H_row p : ℝ)) atTop atTop ∧
      ∀ᶠ p in atTop,
        ∃ g : Grid (P.cell p) b,
          (∀ n, g.H n = (H_row p : ℕ)) ∧
          (∀ n, g.h n = fixedSpacing d (tiledSize B M) p n) ∧
          (∀ n, (tiledSize B M p n : ℕ) = 2 * g.H n * g.m n) ∧
          (∀ᶠ n in atTop, Placeable (g.m n) (g.h n) D) := by
  obtain ⟨b, hb, hp⟩ := can_place hD
  refine ⟨b, hb, hp, canonicalHalfCells_tendsto hb hd, ?_⟩
  let H_row := canonicalHalfCells d b
  let M := multiCellFactor H_row K
  let P : Path c (tiledSize B M) (fixedSpacing d (tiledSize B M)) β Z :=
    fixed_path hc hd_pos hd (tiled_growth B (multiCellFactor_growth H_row hK)) hβ hZ
  filter_upwards [hd.eventually_ge_atTop (2 * b)] with p hdp
  let g := centeredGrid_multiCellGrid P (canonicalHalfCells_bound hb hdp)
  exact ⟨g, fun _ => rfl, fun _ => rfl, fun n => tiledSize_multiCell_eq B H_row K p n,
    hp (P.cell p) g⟩

end TargetActualBoard
