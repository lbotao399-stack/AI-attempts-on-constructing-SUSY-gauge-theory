import LocalBounds.NearBounds
import LocalBounds.WindowError

/-!
# Tilted orbit control for arbitrary positive separation

The free time interval scales with the separation. The index where
all four paths enter their open diamonds is allowed to depend on it.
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

variable {k₀ : ℕ}

theorem Compose.near_inside (k₀ : ℕ) (x z : Spacetime) :
    ∀ᶠ i : ℕ in atTop, ∀ t : ℝ, |t| < rayFloor k₀/4 → ∀ u, siteTest i u ≠ 0 →
      x + u • z + t • basis 0 ∈ diamond x (rayFloor k₀/3) := by
  let W := fun u : ℝ => |(u • z) 0| + ‖space (u • z)‖
  have hc : Continuous W := by unfold W;fun_prop
  have h0 : W 0 = 0 := by simp [W]
  have h₁ : ∀ᶠ u in 𝓝 (0:ℝ), W u < rayFloor k₀/12 :=
    (hc.tendsto 0).eventually (gt_mem_nhds (by rw [h0];exact div_pos (rayFloor_pos k₀) (by norm_num)))
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp h₁
  have shrink : Tendsto (fun j : ℕ => innerTime.rOut / 2^j) atTop (𝓝 (0:ℝ)) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x:=innerTime.rOut)).mul
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).inv_tendsto_atTop)
  filter_upwards [shrink.eventually (gt_mem_nhds hδ)] with i hi
  intro t ht u hu
  have hs := timeBump_support innerTime i (show u ∈ Function.support ⇑(siteTest i) from hu)
  rw [Metric.mem_closedBall] at hs
  have hz : |(u • z) 0| + ‖space (u • z)‖ < rayFloor k₀/12 :=
    h (Metric.mem_ball.mpr (hs.trans_lt hi))
  have zero : space (basis 0) = 0 := by
    ext j
    change (basis 0) j.succ = 0
    simp [basis]
  change |(x + u • z + t • basis 0) 0 - x 0| +
    ‖space (x + u • z + t • basis 0) - space x‖ < rayFloor k₀/3
  rw [map_add,map_add,map_smul _ t,zero,smul_zero,add_zero,add_sub_cancel_left]
  have eq : (x + u • z + t • basis 0) 0 - x 0 = (u • z) 0 + t := by
    simp [basis,add_assoc]
  rw [eq]
  linarith [abs_add_le ((u • z) 0) t]

theorem Compose.near_skew (loc : F.Local g pos t) (a b : Λ)
    (sep : Apart (diamond x (rayFloor k₀/3)) (diamond y (rayFloor k₀/3))) (z w : Spacetime)
    {A B : ℕ → Ops D}
    (ha : ∀ i, curveRead m (F.point a) (siteTest i) (fun u => x+u • z) (A i))
    (hb : ∀ i, curveRead m (F.point b) (siteTest i) (fun u => y+u • w) (B i)) :
    ∀ᶠ i in atTop, nearPair k₀ m (F.parity a) (F.parity b) (A i) (B i) := by
  filter_upwards [near_inside k₀ x z,near_inside k₀ y w] with i hx hy
  intro u hu v hv
  exact curve_local g pos t F loc (diamond_open _ _) (diamond_open _ _) sep a b
    (shift_curve _ _ (ha i) _) (shift_curve _ _ (hb i) _) (hx u hu) (hy v hv)


theorem Compose.reverse_near (h : nearPair k₀ m a b A B) : nearPair k₀ m b a B A :=
  fun t ht u hu => phase_reverse (h u hu t ht)

theorem Compose.near_left (h : nearPair k₀ m a b A B) (h' : nearPair k₀ m a b A' B) (i : ℕ) :
    nearPair k₀ m a b (lineError i A A') B := by
  intro t ht u hu
  have l (X Y Z : Ops D) : (X-Y)*Z = X*Z-Y*Z := sub_mul X Y Z
  have r (X Y Z : Ops D) : X*(Y-Z) = X*Y-X*Z := mul_sub X Y Z
  have k (X Y : Ops D) (c : ℂ) : c • X-c • Y = c • (X-Y) := (smul_sub c X Y).symm
  rw [translate_error,lineError,smul_mul_assoc,l,h t ht u hu,h' t ht u hu,
    mul_smul_comm,r,k,smul_comm]

theorem Compose.near_right (h : nearPair k₀ m a b A B) (h' : nearPair k₀ m a b A B') (i : ℕ) :
    nearPair k₀ m a b A (lineError i B B') :=
  reverse_near (near_left (reverse_near h) (reverse_near h') i)


theorem Compose.near_pair_limit (loc : F.Local g pos t) (a b : Λ)
    (sep : Apart (diamond x (rayFloor k₀/3)) (diamond y (rayFloor k₀/3)))
    {z z' w w' : Spacetime} {A A' B B' : ℕ → Ops D}
    (ha : ∀ i, curveRead m (F.point a) (siteTest i) (linePath x z) (A i))
    (ha' : ∀ i, curveRead m (F.point a) (siteTest i) (linePath x z') (A' i))
    (hb : ∀ i, curveRead m (F.point b) (siteTest i) (linePath y w) (B i))
    (hb' : ∀ i, curveRead m (F.point b) (siteTest i) (linePath y w') (B' i)) (u v : D) :
    Tendsto (fun i => ⟪u,(A i * B i).act v⟫_ℂ - ⟪u,(A' i * B' i).act v⟫_ℂ) atTop (𝓝 0) := by
  let E := fun i => lineError i (A i) (A' i)
  let G := fun i => lineError i (B i) (B' i)
  have h₀ := near_skew g pos loc a b sep z w ha hb
  have h₁ := near_skew g pos loc a b sep z' w ha' hb
  have h₂ := near_skew g pos loc a b sep z' w' ha' hb'
  have left : ∀ᶠ i in atTop, nearPair k₀ m (F.parity a) (F.parity b) (E i) (B i) := by
    filter_upwards [h₀,h₁] with i hi hi'
    exact near_left hi hi' i
  have right : ∀ᶠ i in atTop, nearPair k₀ m (F.parity a) (F.parity b) (A' i) (G i) := by
    filter_upwards [h₁,h₂] with i hi hi'
    exact near_right hi hi' i
  have l := near_vanish (g:=g) pos (P:=E) (Q:=B)
    (Eventually.of_forall fun i => line_error_cost (g:=g) (ha i) (ha' i))
    (Eventually.of_forall fun i => curve_growth (hb i) (line_cont y w)) left width_zero u v
  have r' := near_vanish (g:=g) pos (P:=A') (Q:=G)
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

#print axioms XuGap.Compose.near_inside
#print axioms XuGap.Compose.near_skew
#print axioms XuGap.Compose.reverse_near
#print axioms XuGap.Compose.near_left
#print axioms XuGap.Compose.near_right
#print axioms XuGap.Compose.near_pair_limit
end XuGap
