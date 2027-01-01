import SectorGap.DipoleTotals
import SectorGap.DipoleRows

/-!
# Eliminating the unknown common real and complex constants

The scalar uses three sums for each column and one for the
fixed part. At a zero limiting column both the pairing and its
target must vanish for a successful fit. The formula makes no
invertibility assumption.
-/

noncomputable section
open GoT LatticeGap LatticeDag.FieldNodes
namespace SectorGap.Dipole

variable {ι : Type} [Fintype ι]

def weight (K : Form) (v : ι → Label) (δ : ℝ) : ℝ := max 0 (total K v) + δ

def realFit (K : Form) (u v : ι → Label) (δ : ℝ) : ℝ :=
  (cross K u v).re / weight K v δ

def complexFit (K : Form) (u v : ι → Label) (δ : ℝ) : ℂ :=
  cross K u v / (weight K v δ : ℂ)

def estimate (o : Ops) (n : Names) (K : Form) (δ : ℝ) : ℝ :=
  total K (fixed o n) +
    loss K (stressTarget n) (stressColumn o n) (realFit K (stressTarget n) (stressColumn o n) δ) +
    loss K (traceTarget n) (traceColumn n) (complexFit K (traceTarget n) (traceColumn n) δ)

namespace Model
variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture} (H : Model S G o M)
include H

theorem exact_weight (v : ι → Label) :
    weight (kernel G o) v 0 = total (kernel G o) v := by
  rw [weight,add_zero,max_eq_right (H.nonneg v)]

theorem real_solution {u v : ι → Label} {a : ℝ}
    (h : ∀ i, M.read (u i) = (a : ℂ) • M.read (v i)) :
    loss (kernel G o) u v (realFit (kernel G o) u v 0) = 0 := by
  rw [H.loss_zero]
  intro i
  rw [h]
  by_cases e : total (kernel G o) v = 0
  · rw [(H.vanishes v).mp e i,smul_zero,smul_zero]
  rw [realFit,H.coefficient h,H.exact_weight,← Complex.ofReal_mul,Complex.ofReal_re,
    mul_div_cancel_right₀ _ e]

theorem complex_solution {u v : ι → Label} {z : ℂ}
    (h : ∀ i, M.read (u i) = z • M.read (v i)) :
    loss (kernel G o) u v (complexFit (kernel G o) u v 0) = 0 := by
  rw [H.loss_zero]
  intro i
  rw [h]
  by_cases e : total (kernel G o) v = 0
  · rw [(H.vanishes v).mp e i,smul_zero,smul_zero]
  rw [complexFit,H.coefficient h,H.exact_weight,mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr e)]

theorem exact_iff (n : Names) : estimate o n (kernel G o) 0 ≤ 0 ↔ fits o n M := by
  let K := kernel G o
  let a := realFit K (stressTarget n) (stressColumn o n) 0
  let z := complexFit K (traceTarget n) (traceColumn n) 0
  let x := total K (fixed o n)
  let y := loss K (stressTarget n) (stressColumn o n) a
  let w := loss K (traceTarget n) (traceColumn n) z
  change x + y + w ≤ 0 ↔ _
  have hx : 0 ≤ x := H.nonneg _
  have hy : 0 ≤ y := H.loss_nonneg _ _ _
  have hw : 0 ≤ w := H.loss_nonneg _ _ _
  constructor
  · intro b
    exact ⟨(H.vanishes _).mp (show x = 0 by linarith),
      ⟨a,(H.loss_zero _ _ _).mp (show y = 0 by linarith)⟩,
      z,(H.loss_zero _ _ _).mp (show w = 0 by linarith)⟩
  rintro ⟨m,⟨a',ha⟩,z',hz⟩
  have h1 : x = 0 := (H.vanishes _).mpr m
  have h2 : y = 0 := H.real_solution ha
  have h3 : w = 0 := H.complex_solution hz
  rw [h1,h2,h3,add_zero,add_zero]

end Model
end SectorGap.Dipole

#print axioms SectorGap.Dipole.Model.exact_weight
#print axioms SectorGap.Dipole.Model.real_solution
#print axioms SectorGap.Dipole.Model.complex_solution
#print axioms SectorGap.Dipole.Model.exact_iff
