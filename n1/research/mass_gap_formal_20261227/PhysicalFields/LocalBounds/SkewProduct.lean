import LocalBounds.WindowError

/-!
# Independence of the two one-dimensional point-splitting directions

The threshold is chosen after all four directions are fixed. Each of
the three required pairs of trajectories is separated, and each error
is estimated as a full product before removing its normalization.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose
open Continuum
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 4500

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {S Λ : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : PointFamily m Λ} {w : Momentum} {r : ℝ}
    {n : ℕ} {M : ℝ} {W : ℕ → Ops D}
local notation "OpH" => H →L[ℂ] H

variable (g : Generators m) (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)

variable {A B : Ops D} {x y : Spacetime} {U : D ≃ₗᵢ[ℂ] D} {a b : Bool}

variable {P : Point s} {f : TimeTest} {ξ η : ℝ → Spacetime} {i : ℕ}

variable {A' B' : Ops D}

theorem Compose.skew_pair_limit (loc : F.Local g pos t) (a b : Λ)
    (sep : Apart (diamond x (1/3)) (diamond y (1/3)))
    {z z' w w' : Spacetime} {A A' B B' : ℕ → Ops D}
    (ha : ∀ i, curveRead m (F.point a) (siteTest i) (linePath x z) (A i))
    (ha' : ∀ i, curveRead m (F.point a) (siteTest i) (linePath x z') (A' i))
    (hb : ∀ i, curveRead m (F.point b) (siteTest i) (linePath y w) (B i))
    (hb' : ∀ i, curveRead m (F.point b) (siteTest i) (linePath y w') (B' i)) (u v : D) :
    Tendsto (fun i => ⟪u,(A i * B i).act v⟫_ℂ - ⟪u,(A' i * B' i).act v⟫_ℂ) atTop (𝓝 0) := by
  let E := fun i => lineError i (A i) (A' i)
  let G := fun i => lineError i (B i) (B' i)
  have h₀ := skew_local g pos loc a b sep z w ha hb
  have h₁ := skew_local g pos loc a b sep z' w ha' hb
  have h₂ := skew_local g pos loc a b sep z' w' ha' hb'
  have left : ∀ᶠ i in atTop, windowPair m (F.parity a) (F.parity b) (E i) (B i) := by
    filter_upwards [h₀,h₁] with i hi hi'
    exact left_error hi hi' i
  have right : ∀ᶠ i in atTop, windowPair m (F.parity a) (F.parity b) (A' i) (G i) := by
    filter_upwards [h₁,h₂] with i hi hi'
    exact right_error hi hi' i
  have l := vanish_product (g:=g) pos (P:=E) (Q:=B)
    (Eventually.of_forall fun i => line_error_cost (g:=g) (ha i) (ha' i))
    (Eventually.of_forall fun i => curve_growth (hb i) (line_cont y w)) left width_zero u v
  have r' := vanish_product (g:=g) pos (P:=A') (Q:=G)
    (Eventually.of_forall fun i => curve_growth (ha' i) (line_cont x z'))
    (Eventually.of_forall fun i => line_error_cost (g:=g) (hb i) (hb' i)) right width_zero u v
  have h := l.add r'
  rw [zero_add] at h
  refine h.congr fun i => ?_
  have eq := congrArg (fun T : Ops D => ⟪u,T.act v⟫_ℂ) (error_split (A i) (A' i) (B i) (B' i) i)
  change ⟪u,(A i * B i).act v - (A' i * B' i).act v⟫_ℂ =
    ⟪u,((2:ℂ)^i)⁻¹ • (E i * B i).act v + ((2:ℂ)^i)⁻¹ • (A' i * G i).act v⟫_ℂ at eq
  rw [inner_sub_right,inner_add_right,inner_smul_right,inner_smul_right] at eq
  exact eq.symm

#print axioms XuGap.Compose.skew_pair_limit
end XuGap
