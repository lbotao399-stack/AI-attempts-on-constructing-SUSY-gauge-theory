import ChargeLimit.ContactTranslate
import ChargeLimit.CubePullback
import ChargeLimit.CubeSum

/-! Scalar renormalization of the two upper components. The contact
amplitude multiplies an ordinary four-dimensional Riemann sum. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Contact
variable {N : ℕ+}
open ChargeLimit.Finite

open Ordered
open scoped SchwartzMap

lemma letters_homogeneous {k : ℕ} (M : MatrixZ) (z : ℂ) (l : Fin k → Paper.Field)
    (x : Fin k → Lattice N) (U : GaugeField (N*2)) :
    letters (z • M) l x U = z^k • letters M l x U := by
  have hs (j : Fin k) : Finite.mixed (z • M) (x j) U (l j) =
      z • Finite.mixed M (x j) U (l j) := by
    simp only [Finite.mixed,Matrix.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]
  simpa only [letters,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    (scalar_prod (p:=fun _ => z) hs)

theorem homogeneous {k : ℕ} (N : ℕ+) (a β : ℝ) (c : SU2 → ℝ)
    (M : MatrixZ) (z : ℂ) (l : Fin k → Paper.Field) (f : Points k → ℂ) :
    latticeCorrelation (N:=N) a β c (z • M) l f =
      z^k * latticeCorrelation (N:=N) a β c M l f := by
  rw [latticeCorrelation,latticeCorrelation,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change _ * expectation β c (letters (z • M) l x) = z^k * (_ * expectation β c (letters M l x))
  have he : letters (z • M) l x = fun U => z^k • letters M l x U :=
    funext (letters_homogeneous _ _ _ _)
  rw [he,Step17Prep.Finite.expectation_smul,mul_left_comm]

def amplitude (N : ℕ+) (a β : ℝ) (c : SU2 → ℝ) (z : ℂ) (i k : Fin 4) : ℂ :=
  z^2 * (a:ℂ)^4 * (measured β c (0 : Lattice N) i k : ℂ)

theorem scaled {c : SU2 → ℝ} (hc : IsCutoff c) (hw : IndexWindow N c)
    (a β : ℝ) (z : ℂ) (i k : Fin 4) (f : 𝓢(Points 2,ℂ)) :
    latticeCorrelation (N:=N) a β c (z • (1:MatrixZ)) (doublet i k) f =
      amplitude N a β c z i k * Cubes.quadrature N a (Cubes.diagonal f) := by
  rw [homogeneous,tori hc hw,amplitude,← mul_assoc,← mul_assoc]
  congr 1
  symm
  exact (Equiv.funUnique (Fin 1) (Lattice N)).sum_comp
    (fun x => (a:ℂ)^4 * f (fun _ => position a x))

end ChargeLimit.Contact
