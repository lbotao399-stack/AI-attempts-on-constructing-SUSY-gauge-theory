import LatticeGap.Root

/-!
# The auxiliary ensemble P on the finite lattice

P is a second finite lattice with the same action as the regulator A of `Fields.lean` and other
boundary conditions: one unit of 't Hooft flux in the lattice plane `(0,1)` (the notes' plane 12)
and periodic spin on all four axes.
[OA Vacuum energy zero §1; MG Twisted pair §1]

A configuration is one period `Config n` of links. The links of the cover obey
`U(b + n e_μ) = Ω_μ U(b) Ω_μ⁻¹` with `Ω₀ = iσ₁`, `Ω₁ = iσ₂`, and `Ω₂ = Ω₃ = 1`. These anticommute.
The gluino obeys `X(o + n e_μ) = Ad(Ω_μ) X(o)`. Conjugation with `Ω_μ` has order two, so the cover
configuration is an honest periodic configuration on `2n` sites, `lift U`. The curvature and the
gluino polynomials of `Fields.lean` are read on it. The same ensemble is upstream's
`MagneticGrid/CoverSeam.lean` (`seam`, `coverSquare`), `MagneticSource/BareGauge.lean`
(`twistedGauge`), `MagneticFine/FineForm.lean` (`magneticOverlap`), which have no expectation of
local polynomials.
-/

noncomputable section

open scoped BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01

namespace LatticeGap.Magnetic

/-! ## Transition functions -/

/-- `iσ₁`. -/
def omega0 : SU2 := ⟨⟨colorBasis 0, by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [colorBasis, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.star_eq_conjTranspose]⟩, by
  change Matrix.det (colorBasis 0) = 1
  simp [colorBasis, Matrix.det_fin_two]⟩

/-- `iσ₂`. -/
def omega1 : SU2 := ⟨⟨colorBasis 1, by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [colorBasis, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.star_eq_conjTranspose]⟩, by
  change Matrix.det (colorBasis 1) = 1
  simp [colorBasis, Matrix.det_fin_two]⟩

def omega : Fin 4 → SU2 := ![omega0, omega1, 1, 1]

/-- The flux: the two transition functions commute up to the sign `-1`. -/
theorem omega_flux : fundamental (omega 0) * fundamental (omega 1) =
    -(fundamental (omega 1) * fundamental (omega 0)) := by
  change colorBasis 0 * colorBasis 1 = -(colorBasis 1 * colorBasis 0)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [colorBasis, Matrix.mul_apply, Fin.sum_univ_two]

variable {n : ℕ} [NeZero n]

/-! ## The Dirac operator -/

/-- The link with the transition function of the seam it crosses. -/
def seamLink (U : Config n) (x : Site n) (μ : Fin 4) : SU2 :=
  if (coord x μ).val + 1 = n then U (x, μ) * omega μ else U (x, μ)

/-- `shift` of U01 with the color seam in place of the spin seam. -/
def shift (U : Config n) (μ : Fin 4) : Op n :=
  fun i j => if j.1 = advance i.1 μ ∧ i.2.1 = j.2.1 then
    (adjColor (seamLink U i.1 μ) i.2.2 j.2.2 : ℂ) else 0

def wilsonLap (U : Config n) (μ : Fin 4) : Op n :=
  1 - (1/2:ℂ) • (shift U μ + star (shift U μ))
def wilsonDiff (U : Config n) (μ : Fin 4) : Op n :=
  (1/2:ℂ) • (shift U μ - star (shift U μ))
def wilsonH (U : Config n) : Op n :=
  chir * (-1 + ∑ μ : Fin 4, (wilsonLap U μ + liftSpin (gammaSpin μ) * wilsonDiff U μ))
def overlap (U : Config n) : Op n := (1/2:ℂ) • (1 + chir * polarity (wilsonH U))
def massive (U : Config n) (m : ℝ) : Op n := (m:ℂ) • 1 + ((1-m:ℝ):ℂ) • overlap U
def majorana (U : Config n) (m : ℝ) : Op n := charge * massive U m

/-- `fieldWord` of U01 with the matrix of P. -/
def fieldWord (U : Config n) (m : ℝ) (k : ℕ) (f : Fin k → Slot n → ℂ) : ℂ :=
  orderedWord (slotCount n) k (orderedMatrix (majorana U m))
    (fun j i => f j ((slotOrder n).symm i))

/-- `berezin` with the matrix of P. -/
def berezin (U : Config n) (m : ℝ) : Obs n →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ (fun l : FreeMonoid (Slot n) =>
      fieldWord U m l.toList.length fun j i => if i = l.toList.get j then 1 else 0) ∘ₗ
    ({ toFun := MonoidAlgebra.coeff, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
      MonoidAlgebra ℂ (FreeMonoid (Slot n)) →ₗ[ℂ] (FreeMonoid (Slot n) →₀ ℂ)) ∘ₗ
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℂ) (X := Slot n)).toLinearMap

/-! ## The cover -/

/-- A coordinate modulo `m`. -/
def reduce {k : ℕ} (m : ℕ) [NeZero m] (i : Fin k) : Fin m :=
  ⟨i.val % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne m))⟩

/-- The site of the period below a site of the double cover. -/
def fold (y : Site (2 * n)) : Site n :=
  (reduce n y.1, reduce n y.2.1, reduce n y.2.2.1, reduce n y.2.2.2)

/-- The transition from the period to the copy that contains `y`. Its sign does not matter. -/
def twist (y : Site (2 * n)) : SU2 :=
  (if n ≤ y.2.1.val then omega1 else 1) * (if n ≤ y.1.val then omega0 else 1)

/-- The links of the cover. -/
def lift (U : Config n) : Config (2 * n) :=
  fun l => twist l.1 * U (fold l.1, l.2) * (twist l.1)⁻¹

/-- The period as a part of the double cover. -/
def embed (x : Site n) : Site (2 * n) :=
  (reduce (2*n) x.1, reduce (2*n) x.2.1, reduce (2*n) x.2.2.1,
    reduce (2*n) x.2.2.2)

/-- The gluino at a site of the cover in terms of the gluino of the period. -/
def down : Obs (2 * n) →ₐ[ℂ] Obs n :=
  FreeAlgebra.lift ℂ fun i => ∑ b, (adjColor (twist i.1) i.2.2 b : ℂ) •
    FreeAlgebra.ι ℂ (fold i.1, i.2.1, b)

/-! ## Expectations -/

/-- The gauge weight of A on the plaquettes of the cover, once for each plaquette of the period.
This is the weight with one unit of flux. -/
def gaugeDensity (β : ℝ) (U : Config n) : ℝ :=
  ∏ x : Site n, ∏ μ : Fin 4, ∏ ν : Fin 4,
    if μ < ν then plaquetteWeight β (plaquette (lift U) (embed x) μ ν) else 1

/-- The undivided integral of an observable. -/
def integral (β m : ℝ) (O : Config n → Obs n) : ℂ :=
  ∫ U, (gaugeDensity β U : ℂ) * berezin U m (O U) ∂linkMeasure n

/-- The vacuum integral of P itself. It is not the vacuum integral of A. -/
def vacuum (n : ℕ) [NeZero n] (β m : ℝ) : ℂ := integral (n := n) β m fun _ => 1

/-- The expectation of P. The denominator is the vacuum integral of P. -/
def expect (β m : ℝ) (O : Config n → Obs n) : ℂ := integral β m O / vacuum n β m

theorem expect_one (β m : ℝ) (h : vacuum n β m ≠ 0) : expect (n := n) β m (fun _ => 1) = 1 :=
  div_self h

/-- `shift` of U01 without the antiperiodic seam: the spin of P is periodic on the cover. -/
def coverShift {k : ℕ} [NeZero k] (U : Config k) (μ : Fin 4) : Op k :=
  fun i j => if j.1 = advance i.1 μ ∧ i.2.1 = j.2.1 then
    (adjColor (U (i.1, μ)) i.2.2 j.2.2 : ℂ) else 0

/-- `LatticeGap.spinDiffs` with periodic spin. -/
def coverDiffs {k : ℕ} [NeZero k] (U : Config k) (ds : List (Fin 4)) : Op k :=
  ds.foldr (fun μ M => ((1/2:ℂ) • (coverShift U μ - star (coverShift U μ))) * M) 1

/-- `LatticeGap.factorAt` with periodic spin. -/
def coverFactor {k : ℕ} [NeZero k] (U : Config k) (x : Site k) : Factor → Obs k
  | (.curv ds ρ σ, a) => LatticeGap.factorAt U x (.curv ds ρ σ, a)
  | (.gluino ds α, a) => LatticeGap.row (coverDiffs U ds (x, α, a))

/-- A polynomial of `Fields.lean` in physical units at a site of the cover. -/
def polyAt (a : ℝ) (U : Config n) (y : Site (2 * n)) : Raw →ₐ[ℂ] Obs n :=
  down.comp (FreeAlgebra.lift ℂ fun p =>
    ((a ^ (-(p.1.weight : ℝ) / 2) : ℝ) : ℂ) • coverFactor (lift U) y p)

/-- **The contact of the plus bilinear.** For the overlap operator `D = ½ (1 + γ₅ S)` with
`γ₅² = S² = 1` and inverse `G`, the plus-plus block of `G` is the identity for every gauge field. -/
theorem plus_contact {R : Type*} [Ring R] [Algebra ℂ R] {g S G : R} (hg : g * g = 1) (hS : S * S = 1)
    (hG : ((1 / 2 : ℂ) • (1 + g * S)) * G = 1) (hG' : G * ((1 / 2 : ℂ) • (1 + g * S)) = 1) :
    ((1 / 2 : ℂ) • (1 + g)) * G * ((1 / 2 : ℂ) • (1 + g)) = (1 / 2 : ℂ) • (1 + g) := by
  have two : (2 : ℂ) • ((1 / 2 : ℂ) • (1 + g * S)) = 1 + g * S := by
    rw [smul_smul]; norm_num
  have hL : G * (1 + g * S) = 2 := by
    rw [← two, Algebra.mul_smul_comm, hG', Algebra.smul_def, mul_one, map_ofNat]
  have hR : (1 + g * S) * G = 2 := by
    rw [← two, Algebra.smul_mul_assoc, hG, Algebra.smul_def, mul_one, map_ofNat]
  -- `g G g` and `2 - G` are both inverse to `½ (1 + S g)`
  have h1 : (1 + S * g) * (g * G * g) = 2 := by
    have a : (1 + S * g) * (g * G * g) = g * G * g + S * (g * g) * G * g := by noncomm_ring
    have b : g * ((1 + g * S) * G) * g = g * G * g + (g * g) * S * G * g := by noncomm_ring
    rw [a, hg, mul_one, ← one_mul S, ← hg, ← b, hR, mul_two, add_mul, hg, one_add_one_eq_two]
  have h2 : (2 - G) * (1 + S * g) = 2 := by
    have e : G * (1 + S * g) = 2 * (S * g) := by
      calc G * (1 + S * g) = G * (1 + g * S) * (S * g) + G * (1 - g * (S * S) * g) := by noncomm_ring
        _ = 2 * (S * g) := by rw [hL, hS]; simp [hg]
    rw [sub_mul, e, mul_add, mul_one, add_sub_cancel_right]
  have h3 : g * G * g = 2 - G := by
    have a : (2 - G) * (1 + S * g) * (g * G * g) = (2 - G) * 2 := by rw [mul_assoc, h1]
    rw [h2] at a
    have b : (2 : ℂ) • (g * G * g) = (2 : ℂ) • (2 - G) := by
      simpa [Algebra.smul_def, map_ofNat, two_mul, mul_two] using a
    simpa [smul_smul] using congrArg (fun x => (1 / 2 : ℂ) • x) b
  have h4 : G * g = 2 * g - g * G := by
    calc G * g = g * (g * G * g) + (1 - g * g) * G * g := by noncomm_ring
      _ = 2 * g - g * G := by rw [h3, hg]; noncomm_ring
  have h5 : (1 + g) * G * (1 + g) = 2 * (1 + g) := by
    calc (1 + g) * G * (1 + g) = G + g * G + G * g + g * G * g := by noncomm_ring
      _ = 2 * (1 + g) := by rw [h3, h4, mul_add, mul_one]; abel
  rw [Algebra.smul_mul_assoc, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, h5, smul_smul,
    show (2 : R) * (1 + g) = (2 : ℂ) • (1 + g) by rw [Algebra.smul_def, map_ofNat], smul_smul]
  norm_num

/-- The first step over the seam of axis 0 meets the transition function of `seamLink`. -/
theorem twist_advance (hn : 2 ≤ n) (x : Site n) (h : x.1.val + 1 = n) :
    twist (advance (embed x) 0) = omega 0 := by
  have h1 : ¬ n ≤ (reduce (2*n) x.2.1).val := by
    simp only [reduce]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have h2 : n ≤ (reduce (2*n) x.1 + 1 : Fin (2*n)).val := by
    rw [Fin.val_add]
    simp only [reduce]
    rw [Nat.mod_eq_of_lt (show x.1.val < 2*n by omega)]
    have : ((1 : Fin (2*n)) : ℕ) = 1 := by
      rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
    rw [this, h, Nat.mod_eq_of_lt (by omega)]
  simp only [twist, advance, embed, if_true]
  rw [if_neg (by simpa using h1), if_pos h2, one_mul]
  rfl

end LatticeGap.Magnetic
