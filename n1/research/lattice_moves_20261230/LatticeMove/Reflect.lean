import LatticeDag.Symmetry
import LatticeMove.Mirror
import LatticeMove.HaarFlip

/-!
# The reflection of one lattice axis

The site `c` of the axis goes to `-c`. Links in the direction of the axis are reversed. The complex conjugate of the
overlap operator, taken with `C γ_μ` and a sign on the plane `c = 0`, is the overlap operator of the reflected links.
-/

open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01 LatticeGap LatticeDag
open scoped Matrix BigOperators ComplexConjugate
noncomputable section
namespace LatticeMove

variable {n : ℕ} [NeZero n]

/-! ## Sites and links -/

/-- The reflected site. -/
def rsite (μ : Fin 4) (x : Site n) : Site n :=
  (if μ = 0 then -x.1 else x.1, if μ = 1 then -x.2.1 else x.2.1, if μ = 2 then -x.2.2.1 else x.2.2.1,
    if μ = 3 then -x.2.2.2 else x.2.2.2)

theorem coord_rsite (μ : Fin 4) (x : Site n) (ν : Fin 4) : coord (rsite μ x) ν = if ν = μ then -coord x ν else coord x ν := by
  fin_cases μ <;> fin_cases ν <;> simp [coord, rsite]

theorem rsite_rsite (μ : Fin 4) (x : Site n) : rsite μ (rsite μ x) = x := by
  fin_cases μ <;> simp [rsite]

theorem rsite_step {μ ν : Fin 4} (h : ν ≠ μ) (x : Site n) : rsite μ (advance x ν) = advance (rsite μ x) ν := by
  fin_cases μ <;> fin_cases ν <;> first | exact absurd rfl h | simp [rsite, advance]

theorem rsite_back {μ ν : Fin 4} (h : ν ≠ μ) (x : Site n) : rsite μ (retreat x ν) = retreat (rsite μ x) ν := by
  fin_cases μ <;> fin_cases ν <;> first | exact absurd rfl h | simp [rsite, retreat]

theorem rsite_step_self (μ : Fin 4) (x : Site n) : rsite μ (advance x μ) = retreat (rsite μ x) μ := by
  fin_cases μ <;> simp [rsite, advance, retreat] <;> abel

theorem rsite_back_self (μ : Fin 4) (x : Site n) : rsite μ (retreat x μ) = advance (rsite μ x) μ := by
  fin_cases μ <;> simp [rsite, advance, retreat, neg_add_eq_sub]

/-- The sign on the plane that the reflection maps to itself through the seam. -/
def rsgn (μ : Fin 4) (x : Site n) : ℂ := if (coord x μ).val = 0 then -1 else 1

theorem rsgn_sq (μ : Fin 4) (x : Site n) : rsgn μ x * rsgn μ x = 1 := by unfold rsgn; split <;> simp
theorem rsgn_star (μ : Fin 4) (x : Site n) : star (rsgn μ x) = rsgn μ x := by unfold rsgn; split <;> simp

theorem neg_val_zero (c : Fin n) : (-c).val = 0 ↔ c.val = 0 := by
  rw [← Fin.val_zero n, Fin.val_inj, Fin.val_inj, neg_eq_zero]

theorem rsgn_rsite (μ : Fin 4) (x : Site n) : rsgn μ (rsite μ x) = rsgn μ x := by
  unfold rsgn; rw [coord_rsite, if_pos rfl]; simp only [neg_val_zero]

theorem coord_step (x : Site n) (μ ν : Fin 4) : coord (advance x μ) ν = if ν = μ then coord x ν + 1 else coord x ν := by
  fin_cases μ <;> fin_cases ν <;> simp [coord, advance]

theorem coord_retreat (x : Site n) (μ ν : Fin 4) : coord (retreat x μ) ν = if ν = μ then coord x ν - 1 else coord x ν := by
  fin_cases μ <;> fin_cases ν <;> simp [coord, retreat]

theorem seam_other {μ ν : Fin 4} (h : ν ≠ μ) (x : Site n) :
    spinSeam (rsite μ x) ν = rsgn μ x * rsgn μ (advance x ν) * spinSeam x ν := by
  have h1 : rsgn μ (advance x ν) = rsgn μ x := by unfold rsgn; rw [coord_step, if_neg h.symm]
  rw [h1, rsgn_sq, one_mul]
  unfold spinSeam; rw [coord_rsite, if_neg h]

theorem last_iff (c : Fin n) : c.val + 1 = n ↔ (c + 1).val = 0 := by
  have hn : 0 < n := NeZero.pos n
  have hc := c.isLt
  rw [Fin.val_add]
  constructor
  · intro h
    rcases Nat.lt_or_ge 1 n with h1 | h1
    · rw [Fin.val_one', Nat.mod_eq_of_lt h1, h, Nat.mod_self]
    · have := Nat.mod_lt (c.val + (1 : Fin n).val) hn; omega
  · intro h
    by_contra q
    have h1 : 1 < n := by omega
    rw [Fin.val_one', Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)] at h
    omega

/-- The seam of the reflected link, which starts one site earlier. -/
theorem seam_self (μ : Fin 4) (x : Site n) :
    spinSeam (retreat (rsite μ x) μ) μ = rsgn μ x * rsgn μ (advance x μ) * spinSeam x μ := by
  have e : coord (retreat (rsite μ x) μ) μ = -coord x μ - 1 := by rw [coord_retreat, if_pos rfl, coord_rsite, if_pos rfl]
  have e' : coord (advance x μ) μ = coord x μ + 1 := by rw [coord_step, if_pos rfl]
  unfold spinSeam rsgn
  rw [e, e']
  simp only [last_iff, sub_add_cancel, neg_val_zero]
  split <;> split <;> simp

/-- The reflected links. -/
def rcfg (μ : Fin 4) (U : Config n) : Config n := fun l =>
  if l.2 = μ then (U (retreat (rsite μ l.1) μ, μ))⁻¹ else U (rsite μ l.1, l.2)

theorem rcfg_self (μ : Fin 4) (U : Config n) (x : Site n) : rcfg μ U (x, μ) = (U (retreat (rsite μ x) μ, μ))⁻¹ := if_pos rfl
theorem rcfg_other {μ ν : Fin 4} (h : ν ≠ μ) (U : Config n) (x : Site n) : rcfg μ U (x, ν) = U (rsite μ x, ν) := if_neg h

theorem rcfg_rcfg (μ : Fin 4) (U : Config n) : rcfg μ (rcfg μ U) = U := by
  funext ⟨x, ν⟩
  by_cases h : ν = μ
  · subst h
    rw [rcfg_self, rcfg_self, inv_inv, rsite_back_self, rsite_rsite, retreat_advance]
  · rw [rcfg_other h, rcfg_other h, rsite_rsite]

/-! ## The site part of the antilinear map -/

def rslot (μ : Fin 4) (i : Slot n) : Slot n := (rsite μ i.1, i.2)
theorem rslot_rslot (μ : Fin 4) (i : Slot n) : rslot μ (rslot μ i) = i := by simp [rslot, rsite_rsite]
def rslotE (μ : Fin 4) : Slot n ≃ Slot n := ⟨rslot μ, rslot μ, rslot_rslot μ, rslot_rslot μ⟩
theorem rslot_inj {μ : Fin 4} {i j : Slot n} : rslot μ i = rslot μ j ↔ i = j := (rslotE μ).injective.eq_iff
theorem rsite_inj {μ : Fin 4} {x y : Site n} : rsite μ x = rsite μ y ↔ x = y :=
  ⟨fun h => by rw [← rsite_rsite μ x, h, rsite_rsite], fun h => by rw [h]⟩

/-- Complex conjugation at the reflected slots, with the signs. -/
def Q (μ : Fin 4) (M : Op n) : Op n := fun i j => rsgn μ i.1 * rsgn μ j.1 * star (M (rslot μ i) (rslot μ j))

theorem Q_apply (μ : Fin 4) (M : Op n) (i j : Slot n) :
    Q μ M i j = rsgn μ i.1 * rsgn μ j.1 * star (M (rslot μ i) (rslot μ j)) := rfl

theorem Q_Q (μ : Fin 4) (M : Op n) : Q μ (Q μ M) = M := by
  ext i j
  simp only [Q_apply, star_mul', star_star, rsgn_star, rslot_rslot]
  change rsgn μ i.1 * rsgn μ j.1 * (rsgn μ (rsite μ i.1) * rsgn μ (rsite μ j.1) * M i j) = M i j
  rw [rsgn_rsite, rsgn_rsite]
  linear_combination (rsgn μ j.1 * rsgn μ j.1 * M i j) * rsgn_sq μ i.1 + M i j * rsgn_sq μ j.1

theorem Q_mul (μ : Fin 4) (M M' : Op n) : Q μ (M * M') = Q μ M * Q μ M' := by
  ext i j
  rw [Q_apply, Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp (rslotE μ), star_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Q_apply, Q_apply, star_mul']
  change _ * (star (M _ (rslot μ k)) * star (M' (rslot μ k) _)) = _
  linear_combination (-(rsgn μ i.1 * rsgn μ j.1 * star (M (rslot μ i) (rslot μ k)) * star (M' (rslot μ k) (rslot μ j)))) *
    rsgn_sq μ k.1

theorem Q_star (μ : Fin 4) (M : Op n) : Q μ (star M) = star (Q μ M) := by
  ext i j
  rw [Matrix.star_apply, Q_apply, Q_apply, Matrix.star_apply, star_mul', star_mul', rsgn_star, rsgn_star]
  ring

theorem Q_add (μ : Fin 4) (M M' : Op n) : Q μ (M + M') = Q μ M + Q μ M' := by
  ext i j; simp only [Q_apply, Matrix.add_apply, star_add]; ring

theorem Q_smul (μ : Fin 4) (c : ℂ) (M : Op n) : Q μ (c • M) = star c • Q μ M := by
  ext i j; simp only [Q_apply, Matrix.smul_apply, smul_eq_mul, star_mul']; ring

theorem Q_lift (μ : Fin 4) (S : Matrix (Fin 4) (Fin 4) ℂ) : Q μ (liftSpin (n := n) S) = liftSpin (S.map star) := by
  ext i j
  rw [Q_apply]
  simp only [liftSpin, rslot, rsite_inj, Matrix.map_apply]
  by_cases h : i.1 = j.1
  · rw [h, rsgn_sq, one_mul]; simp only [true_and]; split <;> simp
  · simp [h]

/-- The real structure of the adjoint links. -/
theorem adj_inv (u : SU2) (a b : Fin 3) : adjColor u⁻¹ a b = adjColor u b a := by
  unfold adjColor
  rw [XuGap.ActualU1GaugeAdmissionU01.fund_inv, star_star]
  congr 1
  unfold traceReal
  congr 1
  calc _ = ((colorBasis a * star (fundamental u)) * (colorBasis b * fundamental u)).trace := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]

theorem Q_shift_other {μ ν : Fin 4} (h : ν ≠ μ) (U : Config n) : Q μ (shift U ν) = shift (rcfg μ U) ν := by
  ext i j
  rw [Q_apply]
  simp only [shift, rslot, ← rsite_step h, rsite_inj, rcfg_other h]
  by_cases h1 : j.1 = advance i.1 ν
  · by_cases h2 : i.2.1 = j.2.1
    · simp only [h1, h2, and_self, if_true]
      rw [seam_other h, star_mul', star_mul', star_mul', rsgn_star, rsgn_star]
      have s : star (spinSeam i.1 ν) = spinSeam i.1 ν := by unfold spinSeam; split <;> simp
      rw [s, Complex.star_def, Complex.conj_ofReal]
      linear_combination (spinSeam i.1 ν * (adjColor (U (rsite μ i.1, ν)) i.2.2 j.2.2 : ℂ)) *
        (rsgn μ (advance i.1 ν) * rsgn μ (advance i.1 ν) * rsgn_sq μ i.1 + rsgn_sq μ (advance i.1 ν))
    · simp [h2]
  · simp [h1]

theorem Q_shift_self (μ : Fin 4) (U : Config n) : Q μ (shift U μ) = star (shift (rcfg μ U) μ) := by
  ext i j
  rw [Q_apply, Matrix.star_apply]
  simp only [shift, rslot, rcfg_self]
  have k : rsite μ j.1 = advance (rsite μ i.1) μ ↔ i.1 = advance j.1 μ := by
    rw [← rsite_back_self, rsite_inj]
    constructor
    · intro q; rw [q, advance_retreat]
    · intro q; rw [q, retreat_advance]
  by_cases h1 : i.1 = advance j.1 μ
  · by_cases h2 : i.2.1 = j.2.1
    · rw [if_pos ⟨k.2 h1, h2⟩, if_pos ⟨h1, h2.symm⟩, adj_inv]
      have e : rsite μ i.1 = retreat (rsite μ j.1) μ := by rw [h1, rsite_step_self]
      rw [e, seam_self, ← h1]
      have s : star (spinSeam j.1 μ) = spinSeam j.1 μ := by unfold spinSeam; split <;> simp
      simp only [star_mul', rsgn_star, s, Complex.star_def, Complex.conj_ofReal]
      linear_combination (spinSeam j.1 μ * (adjColor (U (retreat (rsite μ j.1) μ, μ)) i.2.2 j.2.2 : ℂ)) *
        (rsgn μ j.1 * rsgn μ j.1 * rsgn_sq μ i.1 + rsgn_sq μ j.1)
    · rw [if_neg fun q => h2 q.2, if_neg fun q => h2 q.2.symm]; simp
  · rw [if_neg fun q => h1 (k.1 q.1), if_neg fun q => h1 q.1]; simp

end LatticeMove
