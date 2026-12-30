import GoT.Lib.Deriv
import GoT.Lib.Energy
import GoT.Proof.TransferSupport
import GoT.Lib.Lorentz
import GoT.Lib.Point
import GoT.Proof.EnergyDense
import GoT.Proof.ExpansionMotion
import GoT.Proof.SymbolBound
import LatticeGap.Limit

/-!
# One set of labels, many vacua

The lattice limit is a mixture `T` of vacua. A vacuum sector keeps the labels of `T` and everything
that is said about labels alone. It has its own Hilbert space, vacuum, fields and charges. So the
clauses of `SYM` split into two groups. `LabelClauses` pass from the mixture to each sector because
they are the same statements. `OperatorClauses` do not.
-/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology

open MeasureTheory Filter Complex Matrix GoT GoT.Theory

namespace LatticeGap

/-- What depends on the vacuum. -/
structure Sector (T : Theory) where
  H : Type
  [normed : NormedAddCommGroup H]
  [inner : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  U : PoincareRep H
  Ω : U.smooth
  field : T.L →ₗ[ℂ] Test →ₗ[ℂ] Module.End ℂ U.smooth
  Q : Fin 2 → Module.End ℂ U.smooth
  Qb : Fin 2 → Module.End ℂ U.smooth

attribute [instance] Sector.normed Sector.inner Sector.complete

/-- The theory of one sector, with the labels of the mixture. -/
@[reducible] def Sector.theory {T : Theory} (F : Sector T) : Theory :=
  { T with
    H := F.H
    normed := F.normed
    inner := F.inner
    complete := F.complete
    U := F.U
    Ω := F.Ω
    field := F.field
    Q := F.Q
    Qb := F.Qb }

/-- Spaces of labels and their dimensions. -/
structure LabelSpaces (T : Theory) : Prop where
  dim_finite : ∀ n, FiniteDimensional ℂ (T.dim n)
  dim_top : ∀ V, ∃ n, V ∈ T.dim n

/-- Rotations of labels. -/
structure LabelRotations (T : Theory) : Prop where
  rot_dim : ∀ g n, ∀ V ∈ T.dim n, T.rot g V ∈ T.dim n
  rot_poly : ∀ (V : T.L) (ℓ : T.L →ₗ[ℂ] ℂ), ∃ p : MvPolynomial (Bool × Fin 2 × Fin 2) ℂ,
    ∀ A B : SL2, ℓ (T.rot (A, B) V) =
      p.eval fun i => if i.1 then A.1 i.2.1 i.2.2 else B.1 i.2.1 i.2.2

/-- Fields as operators, without locality and without the Lorentz group. -/
structure Fields (T : Theory) : Prop where
  vacuum_norm : ‖(T.Ω : T.H)‖ = 1
  vacuum_trans : ∀ x, T.U.trans x T.Ω = T.Ω
  field_bound : ∀ V, ∃ N : ℕ, ∀ k, ∃ (C : ℝ) (s : Finset (ℕ × ℕ)), ∀ (h : Test) v,
    ‖(T.U.energy k (T.field V h v) : T.H)‖ ≤
      C * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h * ‖(T.U.energy (k + N) v : T.H)‖
  field_star : ∀ V (h h' : Test), (∀ x, h' x = conj (h x)) → ∀ v w : T.U.smooth,
    ⟪(w : T.H), (T.field V h v : T.H)⟫_ℂ = ⟪(T.field (T.star V) h' w : T.H), (v : T.H)⟫_ℂ
  field_trans : ∀ V y (h h' : Test), (∀ x, h' (x + y) = h x) → ∀ v : T.U.smooth,
    T.U.trans y (T.field V h v) =
      (T.field V h' ⟨T.U.trans y v, PoincareRep.trans_mem v.2 y⟩ : T.H)
  cyclic : ∀ v k, ∀ s > 0, ∃ w ∈ T.localVectors, ‖(T.U.energy k (v - w) : T.H)‖ < s

/-- Graded locality. -/
structure Locality (T : Theory) : Prop where
  local_even : ∀ V W, T.par V = V → ∀ f g, Spacelike f g →
    T.field V f * T.field W g = T.field W g * T.field V f
  local_odd : ∀ V W, T.par V = -V → T.par W = -W → ∀ f g, Spacelike f g →
    T.field V f * T.field W g = -(T.field W g * T.field V f)

/-- The forward cone and the Lorentz group. -/
structure Relativity (T : Theory) : Prop where
  spectrum : T.U.SpectrumIn forwardCone
  vacuum_lor : ∀ A, T.U.lor A T.Ω = T.Ω
  field_lor : ∀ V (A A' : SL2) (h h' : Test), A'.1 = A.1.map conj →
    (∀ x, h' (lorentz A x) = h x) → ∀ v : T.U.smooth,
    T.U.lor A (T.field V h v) =
      (T.field (T.rot (A, A') V) h' ⟨T.U.lor A v, PoincareRep.lor_mem v.2 A⟩ : T.H)

/-- One vacuum. False in the mixture. -/
def VacuumUnique (T : Theory) : Prop :=
  ∀ v, (∀ x, T.U.trans x v = v) → v ∈ Submodule.span ℂ {(T.Ω : T.H)}

end LatticeGap
