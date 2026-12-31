import Recon.Compose.QuarterSpin

/-!
# A smaller leaf for `Action.HalfMultiplet`

`HalfMultipletCore` has four of the six clauses of `Action.HalfT`, with the same text. The other two, `φ` is a scalar and `R` is a vector, become
theorems: the lattice turns the
explicit labels of `φ` and `R` in the right way, and `LatticeRotations` with `ShortDistanceFrame` carries this to all rotations.
Sources are quoted from OA `overlap_supercharge_algebra_dec25.md` (`n1/research/overlap_adjoint_20261205/`).
-/

noncomputable section

open Matrix GoT GoT.Theory LatticeGap LatticeGap.Xi LatticeDag LatticeDag.FieldNodes LatticeDag.Symmetry LatticeDag.RingSplit Recon.Quarter
open LatticeDag.RingSplit.FreeModel (freeM)
open XuGap.ActualFiniteSU2OverlapU01 (chargeSpin gammaSpin gradingSpin)

namespace SplitHalf

/-! ## The smaller leaf -/

/-- `Q̄ φ = 0`, `Q R`, the trace of `J`, and `Q̄ J`: the clauses of `Action.HalfT` without the rotations of `φ` and `R`. -/
structure HalfCoreT (T : Theory) : Prop where
  chiral : ∀ α, T.δb α T.φ = 0
  δR : ∀ α β β', T.δ α (T.bi T.R β β') = T.bi (fun μ => T.J μ α) β β' - (4 * T.r / 3 * eps α β) • T.lamb β'
  J_trace : ∀ α β β', T.bi (fun μ => T.J μ α) β β' - T.bi (fun μ => T.J μ β) α β' = (2 * T.r * eps α β) • T.lamb β'
  δbJ : ∀ α' μ α, T.δb α' (T.J μ α) = (T.a : ℂ) • ∑ ν, tm ν α α' •
    (T.Θ μ ν + (1 / 2 : ℂ) • T.C1 μ ν + (1 / 4 : ℂ) • T.C3 μ ν)

/-- **Leaf, core.** The variations in the current multiplet of one chirality, for some numbers `a, r`, the same in all clauses. The equations are
between fields, not vacuum values.
* `chiral` is [Lemma 2 (13), l.254-257: "The two-dimensional space of charged scalars in `V_3` has a basis `φ, φ̄` with `q̄_α̇ φ = 0, q_α φ̄ = 0`"],
with [l.275: "We normalize `φ = M_+`"].
* The others are [Theorem 2 (17), l.322-335: "There are a multiple `R_μ` of the neutral bilinears `XᵀCγ_μγ_5X`, a symmetric conserved class `Θ_{μν}
∈ 𝒱_0/𝒩`, and numbers `r, r̄`, such that
  `q_α R_{ββ̇} = J_{ββ̇α} - (4r/3) ε_{αβ} Λ̄_β̇`, ... `q̄_α̇ J_{μα} = a Σ_ν t^ν_{αα̇} (Θ + ½ 𝒞¹ + (ς/4) 𝒞³)_{μν}` ... Here `ς = ±1` depends on the
orientation in `γ_5` only. The parts of the currents
  with the spin of one spinor are `J_{[β|β̇|α]} = r ε_{αβ} Λ̄_β̇`"], with [l.347: "Here `[·]` is the antisymmetric part with the factor `½`"]. This
gives the factor `2 r` in `J_trace`.
The sign `ς` is `+1` for our `tm` and `lc`, as in `Action.HalfMultiplet`. The other halves of (13) and (17) are the reflections of these. -/
def HalfMultipletCore (P : Programme) : Prop := ∀ s, EnergyZero (P.limit s).T → ∃ (a : ℝ) (r : ℂ), HalfCoreT (Action.withNumbers (P.limit s).T a r 0)

/-! ## The name `R` -/

/-- The bilinear `λᵀ M λ` in the gluino, a singlet of colour. -/
def bil (M : Matrix (Fin 4) (Fin 4) ℂ) : Raw :=
  ∑ α, ∑ β, ∑ a : Fin 3, M α β • (FreeAlgebra.ι ℂ (Letter.gluino [] α, a) * FreeAlgebra.ι ℂ (Letter.gluino [] β, a))

/-- The bilinear `λᵀ C γ_μ γ_5 λ` of the axis `μ` of `E4`, which is the lattice direction `μ - 1`. -/
def axialRaw (μ : Fin 4) : Raw := bil (chargeSpin * gammaSpin (μ - 1) * gradingSpin)

/-- **The choice of the notes for the name `R`**, as `Xi.PlusName` for `φ`: one multiple for all four components.
[Theorem 2, l.322: "There are a multiple `R_μ` of the neutral bilinears `XᵀCγ_μγ_5X`"; l.358: "The matrices `M_s^{(3)}` act on the neutral bilinears
as numbers"] -/
def AxialName (n : Names) : Prop := ∃ c : ℂ, ∀ μ, (n.R μ).1 = c • classicalZero.mkQ (axialRaw μ)

/-- **Condition on the list of names, not a leaf**, beside `QuarterCurrent`: the labels of `R` are a vector under the quarter turns of the lattice.
It follows from `AxialName`
(`quarterAxial_of_name`), so it holds for the notes by the definition of `R`. -/
def QuarterAxial (n : Names) : Prop := ∀ ρ σ, ρ ≠ σ → ∀ ν, lquarter ρ σ (n.R (ν + 1)) = (dirSign σ ν : ℂ) • n.R (Equiv.swap ρ σ ν + 1)

/-! ## The routine nodes, all closed -/

/-- **N1.** The plus bilinear is invariant under the quarter turns. -/
def PlusTurn : Prop := ∀ ρ σ, ρ ≠ σ → quarter ρ σ plusRaw = plusRaw

/-- **N2.** The axial bilinears are a vector under the quarter turns. -/
def AxialTurn : Prop := ∀ ρ σ, ρ ≠ σ → ∀ ν, quarter ρ σ (axialRaw (ν + 1)) = (dirSign σ ν : ℂ) • axialRaw (Equiv.swap ρ σ ν + 1)

/-- **N3.** In a theory with the free multiplet, a label of dimension at most `7/2` that the lifted quarter turns fix is a scalar. -/
def ScalarOfTurns : Prop := ∀ (T : Theory) (F : Frame freeM T), F.Free3 → LabelRotations T → ∀ V ∈ T.dim 7,
  (∀ ρ σ, ρ ≠ σ → ∀ κ, IsLift ρ σ κ → T.rot κ V = V) → ∀ g, T.rot g V = V

/-- **N4.** The same for four labels that the lifted quarter turns move as a vector. -/
def VectorOfTurns : Prop := ∀ (T : Theory) (F : Frame freeM T), F.Free3 → LabelRotations T → ∀ X : Fin 4 → T.L, (∀ μ, X μ ∈ T.dim 7) →
  (∀ ρ σ, ρ ≠ σ → ∀ κ, IsLift ρ σ κ → ∀ ν, T.rot κ (X (ν + 1)) = (dirSign σ ν : ℂ) • X (Equiv.swap ρ σ ν + 1)) →
  ∀ A B b b', T.rot (A, B) (T.bi X b b') = ∑ c, ∑ c', ((A⁻¹).1 b c * (B⁻¹).1 b' c') • T.bi X c c'

end SplitHalf
