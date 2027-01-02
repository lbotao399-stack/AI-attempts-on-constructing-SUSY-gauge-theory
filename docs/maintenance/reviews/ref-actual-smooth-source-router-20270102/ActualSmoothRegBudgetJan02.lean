import YM.CF.Vp929.Budget.Correction

/-! Concrete native regular smooth startup value. This is not the complete
forced correction or Bon certificate. It keeps the literal solvent(top) and
normalizes each physical face's anchor partition by its own touched cardinal. -/
noncomputable section
namespace YM.CF.Py.Rate
open Finset Matrix Complex Lattice SU RG WilsonStartup Scree Pastry
open scoped BigOperators Classical Matrix.Norms.Frobenius

/-- k is the SAME original physical trace cutoff c(g)=k(Re tr fund g).
The weak separator is a smooth auxiliary bump, not a change of k. -/
def actualSmoothTopEJan02 (k : ℝ → ℝ) (κ t d : ℝ) (ζ : ℂ) (g : SU.E) : ℂ :=
  let s := 2 * SU.group.price g
  let χ := 1 - Real.smoothTransition ((s-t^2)/(3*t^2))
  let q := if 0 < k (trace (SU.fund g)).re then
      χ*(Real.log (k (trace (SU.fund g)).re / k 2) + κ*s)
    else 0
  (q:ℂ) - ζ * ((1-d)*(s^3/16-s^4/128):ℝ)

/-- One physical face contributes to its actual four corners, never a
coordinate-order-dependent arbitrary anchor.  Its support is the true
touched site set, not one numerical link projection. -/
def actualSmoothRegBudgetJan02 {n : Side} (k : ℝ → ℝ) (κ t d : ℝ)
    (ζ : ℂ) : RegBudget n :=
  fun X U => ∑ p : Face (Per (More n)),
    if X.val.2 = touched p then
      (Pastry.hollow (actualSmoothTopEJan02 k κ t d ζ
        (faceValue U p) / ((touched p).card : ℂ)) : Cipher n)
    else 0

/-- Explicit native real-linear complexification of one concrete Corr value
family. The full smooth forced-source router supplies the second coordinate. -/
def actualSmoothStartJan02 {n : Side} (k : ℝ → ℝ) (κ t d : ℝ)
    (force : ℂ → ForceBudget n) (z : ℂ) : Pair (Corr n) :=
  let C : ℂ → Corr n := fun w => (actualSmoothRegBudgetJan02 k κ t d w, force w)
  ((1/2:ℂ) • (C z + C (star z)), (1/(2*Complex.I):ℂ) • (C z - C (star z)))

theorem actualSmoothStartRealJan02 {n : Side} (k : ℝ → ℝ) (κ t d : ℝ)
    (force : ℂ → ForceBudget n) (x : ℝ) :
    (actualSmoothStartJan02 k κ t d force (x:ℂ)).2 = 0 := by
  simp [actualSmoothStartJan02]

end YM.CF.Py.Rate
