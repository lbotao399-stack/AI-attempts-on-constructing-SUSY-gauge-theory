import XuGap.SpinorBand

/-!
# The mixed identity for every real null ray

Use different coefficients in the two spin spaces. On a physical
ray the second spinor will be the conjugate of the first.
-/
noncomputable section
open Real
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

theorem spinEval_mixed {R : Type*} [Ring R] [Algebra ℂ R]
    {A B : Fin 2 → R} {L : Fin 2 → Fin 2 → R}
    (h : ∀ i j, A i * B j + B j * A i = (2:ℂ) • L i j) (u z : WeylPair) :
    spinEval u A * spinEval z B + spinEval z B * spinEval u A =
    (2:ℂ) • spinEval u (fun i => spinEval z (L i)) := by
  have aux (i) : A i * spinEval z B + spinEval z B * A i = (2:ℂ) • spinEval z (L i) := by
    simp only [spinEval,mul_add,add_mul,mul_smul_comm,smul_mul_assoc]
    rw [add_add_add_comm,← smul_add,← smul_add,h,h,smul_comm (z 0),smul_comm (z 1),smul_add]
  unfold spinEval at *
  change (u 0 • A 0 + u 1 • A 1) * spinEval z B +
    spinEval z B * (u 0 • A 0 + u 1 • A 1) = _
  rw [mul_add,add_mul,mul_smul_comm,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,
    add_add_add_comm,← smul_add,← smul_add]
  change u 0 • (A 0 * spinEval z B + spinEval z B * A 0) +
    u 1 • (A 1 * spinEval z B + spinEval z B * A 1) = _
  exact (congrArg₂ (· + ·) (congrArg (u 0 • ·) (aux 0))
    (congrArg (u 1 • ·) (aux 1))).trans (by
      dsimp only
      rw [smul_comm (u 0),smul_comm (u 1),← smul_add])

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {P F : ℝ → H →L[ℂ] H} {G : Superalgebra D}
    {r : EnergyCut (G.P 0) F} {E : ℝ} {u : WeylPair} {Ω : H}

structure EnergySpinPair (P : ℝ → H →L[ℂ] H) (Ω : H) where
  q : ℝ → H →L[ℂ] H
  b : ℝ → H →L[ℂ] H
  l : ℝ → H →L[ℂ] H
  mixed : ∀ E, 0 < E → q E * b E + b E * q E = (2:ℂ) • l E
  bound : ∀ E, 0 < E → ‖q E‖ ≤ 2*√E ∧ ‖b E‖ ≤ 2*√E
  zero : ∀ E, 0 < E → q E Ω = 0 ∧ b E Ω = 0
  preserve : ∀ E, 0 < E → Commute (P E) (q E) ∧ Commute (P E) (b E)

def JointInterior.spinPair [CompleteSpace H] (a : JointInterior G r P)
    (o : D) (ho : G.P 0 o = 0) (hu : spinRay u 0 = 1)
    (L : ℝ → Fin 2 → Fin 2 → H →L[ℂ] H)
    (h : ∀ E, 0 < E → ∀ i j, G.bandQ r i E * G.bandBar r j E +
      G.bandBar r j E * G.bandQ r i E = (2:ℂ) • L E i j) :
    EnergySpinPair P (o:H) where
  q := G.rayQ r u
  b := G.rayBar r (conj u)
  l E := spinEval u fun i => spinEval (conj u) (L E i)
  mixed E he := spinEval_mixed (h E he) u (conj u)
  bound _ he := ⟨(G.unit_cost r he.le hu).1,(G.unit_cost r he.le (unit_ray_conj hu)).2⟩
  zero _ he := ⟨(Superalgebra.ray_zero (r := r) o ho he u).1,
    (Superalgebra.ray_zero (r := r) o ho he (conj u)).2⟩
  preserve _ he := ⟨(a.ray_commute he u).1,(a.ray_commute he (conj u)).2⟩

#print axioms XuGap.spinEval_mixed
end XuGap
