import ChargeLimit.WardPlace

/-! Couple a current to the very same rows used at the other
sites. The coefficients may vary with the regulator. -/
noncomputable section
open Paper Matrix MeasureTheory
namespace ChargeLimit.LatticeWard
open ChargeLimit.Finite Contact
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ} {Z : MatrixZ} {k : ℕ}
variable {O A B : Observable N} {x : Fin k → Lattice N} {l : Fin k → Paper.Field}
variable {J : Current N}
open Ordered Filter
open scoped SchwartzMap Topology
variable {a : ℝ} {g : 𝓢(Points (k+1),ℂ)} {L : Regulators}

abbrev Coefficients := Fin 4 → Fin 4 → Paper.Field → ℂ

def coupled (Z : MatrixZ) (R : Coefficients) : Current N := fun p μ α U =>
  ∑ b, R μ α b • Finite.mixed Z p U b

theorem coupled_admissible (N : ℕ+) (Z : MatrixZ) (R : Coefficients) :
    Admissible (coupled (N:=N) Z R) := by
  intro p μ α
  exact (Smooth.sum _ (fun b =>
    (smooth_const (R μ α b)).smul (smooth_mixed Z p b))).tame

def signedRow (j : Fin (k+1)) (l : Fin k → Paper.Field) (R : Coefficients) : Coefficients :=
  fun μ α b => R μ α b * cross (trail j l) b

lemma signed_last (l : Fin k → Paper.Field) (R : Coefficients) :
    signedRow (Fin.last k) l R = R := by
  funext μ α b
  simp [signedRow,cross,trail_last]

theorem pair_coupled (β : ℝ) (hc : IsCutoff c) (hz : Graded Z) (R : Coefficients)
    (j : Fin (k+1)) (l : Fin k → Paper.Field) (x : Fin k → Lattice N)
    (p : Lattice N) (μ α : Fin 4) :
    pair β c (letters Z l x) (coupled Z R p μ α) =
      ∑ b, signedRow j l R μ α b * expectation β c (letters Z (place j b l) (place j p x)) := by
  let F := fun b => letters Z (place j b l) (place j p x)
  have h : ∀ b, Readable β c (F b) := fun _ => readable β hc (smooth_letters _ _ _).tame
  rw [pair,← expect_combo h (signedRow j l R μ α)]
  apply congrArg (expectation (N:=N) β c)
  funext U
  simp only [F,coupled,Finset.mul_sum,mul_smul_comm,pass hz l x U j,signedRow,mul_smul]

def edge (a : ℝ) (g : Points (k+1) → ℂ) (j : Fin (k+1)) (μ : Fin 4)
    (y : Fin (k+1) → Lattice N) :=
  g (sample a (Function.update y j (y j + unitStep μ))) - g (sample a y)

lemma edge_place (a : ℝ) (g : Points (k+1) → ℂ) (j : Fin (k+1)) (μ : Fin 4)
    (x : Fin k → Lattice N) (p : Lattice N) :
    edge a g j μ (place j p x) = -drop (probe a g j x) μ p := by
  rw [edge,place_self,place_change,drop,neg_sub]
  rfl

end ChargeLimit.LatticeWard
