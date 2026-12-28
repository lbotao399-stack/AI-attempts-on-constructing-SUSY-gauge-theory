import LocalBounds.TimePoint

/-!
# Graded locality under a second time average

All pairings and adjoints below are on the same smooth domain. We pass
one factor at a time through a weak integral. No closed extension of a
field and no product-domain Fubini assertion enters the argument.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose
open Continuum
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    (g : Generators m) (pos : ∀ x : D, 0 ≤ (⟪x,s.energy x⟫_ℂ).re)
    (A : Point s) (f : TimeTest)
local notation "OpH" => H →L[ℂ] H

def Compose.oppositePoint (A : Point s) : Point s where
  order := A.order
  cost := A.cost
  nonneg := A.nonneg
  form := {
    toFun u := {
      toFun v := conj (A.form v u)
      map_add' v w := by simp only [map_add,LinearMap.add_apply]
      map_smul' c v := by simp [map_smulₛₗ] }
    map_add' u v := by ext w; exact by simp [map_add]
    map_smul' c u := by ext v; exact by simp [map_smul] }
  poly e he u v hu hv := by
    change ‖conj (A.form v u)‖ ≤ _
    rw [RCLike.norm_conj,mul_right_comm _ ‖u‖]
    exact A.poly e he v u hv hu

theorem Compose.time_core_pair (x : Spacetime) :
    ∃ C, CoreAdjoint ((Temporal.atPoint g pos A x).smear f) C :=
  ⟨_, Chart.pair (Chart.line x) g pos (A:=A) (B:=oppositePoint A)
    (fun _ _ => rfl) f⟩

theorem Compose.time_inner_translate (x : Spacetime) (u v : D) :
    ⟪m.move x u,Temporal.smear g pos A f (m.move x v)⟫_ℂ =
      ⟪u,(Temporal.atPoint g pos A x).smear f v⟫_ℂ := by
  change ⟪_,Chart.time.smear g pos A f _⟫_ℂ =
    ⟪_,(Chart.line x).smear g pos A f _⟫_ℂ
  rw [Chart.weak,Chart.weak]
  apply integral_congr_ae
  filter_upwards with t
  have hh (w : D) : m.move (Chart.time.eval t) (m.move x w) =
      m.move ((Chart.line x).eval t) w := by
    apply Subtype.ext
    change (m.U (t • basis 0) * m.U x) w = m.U (x + t • basis 0) w
    rw [← m.add,add_comm]
  rw [hh,hh]

theorem Compose.time_weak_average (hf : (∫ t, ‖f t‖) = 1) (x : Spacetime)
    (p : TimeTest) (u v : D) :
    ⟪u,(Temporal.atPoint g pos (timePoint g pos A f hf) x).smear p v⟫_ℂ =
      ∫ t, p t * ⟪u,(Temporal.atPoint g pos A (x+t • basis 0)).smear f v⟫_ℂ := by
  change ⟪u,(Chart.line x).smear g pos (timePoint g pos A f hf) p v⟫_ℂ = _
  rw [Chart.weak]
  apply integral_congr_ae
  filter_upwards with t
  rw [time_point_regular,time_inner_translate]
  rfl

omit [CompleteSpace H] in
theorem Compose.time_integral_commute {B X : Module.End ℂ D} (p : TimeTest) (c : ℂ)
    (Y : ℝ → Module.End ℂ D) (pair : ∃ C, CoreAdjoint B C)
    (weak : ∀ u v : D, ⟪u,X v⟫_ℂ = ∫ t, p t * ⟪u,Y t v⟫_ℂ)
    (comm : ∀ t, p t ≠ 0 → Y t * B = c • (B * Y t)) :
    X * B = c • (B * X) := by
  obtain ⟨C,hC⟩ := pair
  have adj (u v : D) : ⟪u,B v⟫_ℂ = ⟪C u,v⟫_ℂ := by
    rw [← inner_conj_symm,hC,inner_conj_symm]
  apply LinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [Module.End.mul_apply,LinearMap.smul_apply,Module.End.mul_apply,
    inner_smul_right,adj,weak,weak,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : p t = 0
  · simp [ht]
  have eq := DFunLike.congr_fun (comm t ht) v
  rw [Module.End.mul_apply,LinearMap.smul_apply,Module.End.mul_apply] at eq
  rw [eq,inner_smul_right,adj,mul_left_comm]

theorem Compose.time_pair_commute (B : Point s) (h : TimeTest)
    (hf : (∫ t, ‖f t‖) = 1) (hh : (∫ t, ‖h t‖) = 1)
    (x y : Spacetime) (p q : TimeTest) (a b : Bool)
    (comm : ∀ t, p t ≠ 0 → ∀ u, q u ≠ 0 →
      (Temporal.atPoint g pos A (x+t • basis 0)).smear f *
        (Temporal.atPoint g pos B (y+u • basis 0)).smear h =
        gradePhase a b • ((Temporal.atPoint g pos B (y+u • basis 0)).smear h *
          (Temporal.atPoint g pos A (x+t • basis 0)).smear f)) :
    (Temporal.atPoint g pos (timePoint g pos A f hf) x).smear p *
      (Temporal.atPoint g pos (timePoint g pos B h hh) y).smear q =
      gradePhase a b • ((Temporal.atPoint g pos (timePoint g pos B h hh) y).smear q *
        (Temporal.atPoint g pos (timePoint g pos A f hf) x).smear p) := by
  let code := gradePhase a b
  have flip {U V : Module.End ℂ D} (e : U * V = code • (V * U)) :
      V * U = code • (U * V) := by
    rw [e,smul_smul,show code * code = 1 by
      cases a <;> cases b <;> simp [code,gradePhase],one_smul]
  apply time_integral_commute p code _ (time_core_pair g pos _ _ _)
    (time_weak_average g pos A f hf x p)
  intro t ht
  apply flip
  apply time_integral_commute q code _ (time_core_pair g pos _ _ _)
    (time_weak_average g pos B h hh y q)
  exact fun u hu => flip (comm t ht u hu)

#print axioms XuGap.Compose.time_core_pair
#print axioms XuGap.Compose.time_inner_translate
#print axioms XuGap.Compose.time_weak_average
#print axioms XuGap.Compose.time_integral_commute
#print axioms XuGap.Compose.time_pair_commute
end XuGap
