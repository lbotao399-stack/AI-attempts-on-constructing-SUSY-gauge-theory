import GoT.Defs

/-!
# The limit of the lattice theory

`Trajectory` fixes the lattices and couplings, `Renormalization` the lattice fields.
`IsLatticeLimit` says that all their correlation functions converge to those of a family of
theories `T λ`, averaged over `λ`. Each `T λ` is meant to be one pure vacuum.
-/

noncomputable section

open scoped BigOperators ContDiff InnerProductSpace Topology

open MeasureTheory Filter Complex GoT

namespace LatticeGap

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

/-! ## Correlation functions of a continuum theory at Euclidean points -/

/-- `Im (z_{j+1} - z_j)` lies in the open forward cone. -/
def tube (k : ℕ) : Set (Fin k → Fin 4 → ℂ) :=
  {z | ∀ i j : Fin k, i.val + 1 = j.val → 0 < (z j 0 - z i 0).im ∧
    ∑ s : Fin 3, (z j s.succ - z i s.succ).im ^ 2 < (z j 0 - z i 0).im ^ 2}

/-- `F` is holomorphic in the tube and its boundary value is `⟨Ω, φ_{V₁}(x₁) ⋯ φ_{V_k}(x_k) Ω⟩`.
There is at most one such `F` on the tube. -/
def Continues (T : Theory) {k : ℕ} (V : Fin k → T.L) (F : (Fin k → Fin 4 → ℂ) → ℂ) : Prop :=
  DifferentiableOn ℂ F (tube k) ∧ ∀ h : Fin k → Test, (∀ j, HasCompactSupport (h j)) →
    Tendsto (fun ε : ℝ => ∫ x : Fin k → E4,
        F (fun j μ => (x j μ : ℂ) + if μ = 0 then (ε * j.val : ℝ) * I else 0) * ∏ j, h j (x j))
      (𝓝[>] 0)
      (𝓝 ⟪(T.Ω : T.H), ((List.ofFn fun j => T.field (V j) (h j)).prod T.Ω : T.H)⟫_ℂ)

/-- The point `t = i x₄` over a Euclidean point. -/
def euclid {k : ℕ} (x : Fin k → E4) : Fin k → Fin 4 → ℂ :=
  fun j μ => if μ = 0 then (x j 0 : ℂ) * I else (x j μ : ℂ)

/-- Compact supports, one after the other in Euclidean time. -/
def TimeOrdered {k : ℕ} (f : Fin k → Test) : Prop :=
  (∀ j, HasCompactSupport (f j)) ∧
    ∀ i j, i < j → ∀ x ∈ tsupport (f i), ∀ y ∈ tsupport (f j), x 0 < y 0

end LatticeGap
