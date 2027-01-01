import GoT.Defs
import GoT.Lib.Lorentz
import GoT.Lib.Terms
import LatticeGap.Checks.Sector
import LatticeGap.Nodes
import GapAverage.Port.SectorStatements

/-! Bookkeeping of the paper proof of `SectorExpansion` (SECTORS.md, §6). Only integer shapes are
needed, all clauses about labels are the same in a sector, and parity squares to one. -/

noncomputable section

open scoped InnerProductSpace Topology

open MeasureTheory Filter Complex GoT GoT.Theory

open GapAverage.Port

namespace LatticeGap

theorem shape_mono {κ κ' r : ℝ} (h : κ ≤ κ') : Shape κ r ⊆ Shape κ' r := fun _ hp =>
  ⟨hp.1, hp.2.1, hp.2.2.1.trans (mul_le_mul_of_nonneg_right h dist_nonneg),
    hp.2.2.2.trans (mul_le_mul_of_nonneg_right h dist_nonneg)⟩

/-- The remainder in one theory, for one shape and one pair of labels. -/
def Rem {T : Theory} {n m : ℕ} (S : T.ShortDistance n m) (F : Sector T) (κ : ℝ) (V W : T.L) : Prop :=
  ∃ C : ℝ, ∀ x y, (x, y) ∈ Shape κ (S.r₀ κ) → x 0 = 0 → y 0 = 0 →
    ∀ f g e : ℕ → Test, ShrinksTo x f → ShrinksTo y g → ShrinksTo 0 e →
    ∀ v w : F.theory.U.smooth, ∀ s > 0, ∀ᶠ j in atTop,
      ‖⟪(w : F.theory.H), (F.theory.field V (f j) (F.theory.field W (g j) v) - S.c x y V W • v
          - F.theory.field (S.D x y V W) (e j) v : F.theory.U.smooth)⟫_ℂ‖ ≤
        C * dist x y ^ S.δ * ‖(F.theory.U.energy S.weight w : F.theory.H)‖ *
          ‖(F.theory.U.energy S.weight v : F.theory.H)‖ + s

theorem expansion_of_integer_shapes {T : Theory} {n m : ℕ} (S : T.ShortDistance n m) (F : Sector T)
    (h : ∀ q : ℕ, ∀ V ∈ T.dim n, ∀ W ∈ T.dim m, Rem S F q V W) :
    ∃ S' : F.theory.ShortDistance n m, S'.c = S.c ∧ S'.D = S.D := by
  have sub (κ : ℝ) : Shape κ (S.r₀ ⌈κ⌉₊) ⊆ Shape ⌈κ⌉₊ (S.r₀ ⌈κ⌉₊) := shape_mono (Nat.le_ceil κ)
  exact ⟨{ order := S.order
           weight := S.weight
           δ := S.δ
           δ_pos := S.δ_pos
           c := S.c
           D := S.D
           D_mem := S.D_mem
           r₀ := fun κ => S.r₀ ⌈κ⌉₊
           r₀_pos := fun κ => S.r₀_pos _
           remainder := fun κ V hV W hW => by
             obtain ⟨C, hC⟩ := h ⌈κ⌉₊ V hV W hW
             exact ⟨C, fun x y hp => hC x y (sub κ hp)⟩
           growth := fun κ V hV W hW ℓ => by
             obtain ⟨C, K, hC⟩ := S.growth ⌈κ⌉₊ V hV W hW ℓ
             exact ⟨C, K, fun x y hp => hC x y (sub κ hp)⟩
           continuous := fun κ V hV W hW ℓ =>
             ⟨(S.continuous ⌈κ⌉₊ V hV W hW ℓ).1.mono (sub κ),
               (S.continuous ⌈κ⌉₊ V hV W hW ℓ).2.mono (sub κ)⟩
           covariant := S.covariant }, rfl, rfl⟩

/-- So `SectorExpansion` is the remainder in almost every sector, for integer shapes. -/
theorem sectorExpansion_of_rem
    (h : ∀ T : Theory, LabelSpaces T → LabelRotations T → OperatorLaws T →
      ∀ D : Decomposition T, MixtureLaws D → ∀ n m (S : T.ShortDistance n m),
      ∀ᵐ a ∂D.μ, ∀ q : ℕ, ∀ V ∈ T.dim n, ∀ W ∈ T.dim m, Rem S (D.F a) q V W) : SectorExpansion :=
  fun T l r o D hD n m S =>
    (h T l r o D hD n m S).mono fun a ha => expansion_of_integer_shapes S (D.F a) ha

end LatticeGap
