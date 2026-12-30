import WardDag.AngularDerivative
import WardLib.ArcTurn
import GoT.Stmt.ExpansionMotion
import GoT.Stmt.PointField
import GoT.Proof.ExpansionMotion
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory

namespace GoT
namespace WardProof.AngularDerivative
open Theory ArcMotion

variable {T : Theory} {N M : ℕ} (S : T.ShortDistance N M)

/-- Coordinates blind to numbers follow the motion. -/
theorem blind (EM : Stmt.ExpansionMotion) (h : Core T) {n m : ℕ} (hn : n + 2 ≤ N) (hm : m + 2 ≤ M)
    (ℓ : T.L →ₗ[ℂ] ℂ) (l0 : ∀ V, T.Static V → ℓ V = 0) {V W : T.L} (hV : V ∈ T.dim n) (hW : W ∈ T.dim m) :
    Moves S 0 ℓ V W := by
  obtain ⟨C, δ, r, d0, r0, H⟩ := EM T h n m V hV W hW (Radial.res h S (by omega) (by omega))
    (Radial.res h S hn (by omega)) (Radial.res h S (by omega) hm) (1 / 2) ℓ l0
  refine ⟨C, δ, r, d0, r0, fun x y cx cy z ρ on => ?_⟩
  simp only [ob, zero_mul, zero_add]
  exact H x y cx cy z ρ on

/-- The vacuum value of the product follows the motion. -/
theorem vacuum (PF : Stmt.PointField) (h : Core T) {n m : ℕ} (hn : n + 2 ≤ N) (hm : m + 2 ≤ M)
    (vev : T.L →ₗ[ℂ] ℂ) (hv : ∀ V (h : Test), ⟪(T.Ω : T.H), (T.field V h T.Ω : T.H)⟫_ℂ = vev V * ∫ x, h x)
    {V W : T.L} (hV : V ∈ T.dim n) (hW : W ∈ T.dim m) : Moves S 1 vev V W := by
  have le := min_le_left (S.r₀ (1 / 2)) 1
  obtain ⟨B, hB⟩ := ExpansionMotion.forms (Radial.res h S (by omega) (by omega)) (Radial.res h S hn (by omega))
    (Radial.res h S (by omega) hm) V W PF h hV hW (1 / 2) S.δ (min (S.r₀ (1 / 2)) 1) le_rfl le_rfl le_rfl S.δ_pos
    le le le (min_le_right _ _) T.Ω T.Ω
  refine ⟨B, S.δ, min (S.r₀ (1 / 2)) 1, S.δ_pos, lt_min (S.r₀_pos _) one_pos, fun x y cx cy z ρ on => ?_⟩
  refine le_of_forall_pos_le_add fun s s0 => ?_
  obtain ⟨η, η0, H⟩ := hB ρ x y ⟨cx, cy, z, on⟩ s s0
  obtain ⟨e, he⟩ := Probe.shr (0 : E4)
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt η0
  have k := H (e j) ⟨(he j).1, (he j).2.1, (he j).2.2.trans (Metric.closedBall_subset_closedBall hj.le)⟩
  have o : ⟪(T.Ω : T.H), (T.Ω : T.H)⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h.vacuum_norm]; simp
  have m (X : T.L) : ExpansionMotion.mat T.Ω T.Ω (e j) X = vev X := by
    refine (hv X (e j)).trans ?_
    rw [(he j).2.1, mul_one]
  simp only [o, m, mul_one] at k
  refine (le_of_eq ?_).trans k
  simp only [ob, one_mul]
  congr 2
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [ExpansionMotion.velc, ExpansionMotion.vel, map_sum, map_add, map_smul, smul_eq_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [Radial.res]
  ring

end WardProof.AngularDerivative

/-- **N7.** Both coordinates of a probe follow the motion of the two points along spatial curves. On the circle through
two fixed spatial directions the coefficients lie in a finite-dimensional space of functions of the angle, where the
integrated equation bounds the derivative. Unitary pairs carry this circle to every other one. -/
theorem WardProof.AngularDerivative : Stmt.ExpansionMotion → Stmt.PointField → Stmt.VacuumValue → Stmt.StaticField →
    Stmt.RotationCovariance → Ward.AngularFinite → Ward.AngularDerivative := by
  intro EM PF VV SF RC AF T h n m N M S hn hm V hV W hW P
  exact WardProof.ArcMotion.main AF SF VV RC h hn hm
    (fun vev hv _ hV _ hW => WardProof.AngularDerivative.vacuum S PF h hn hm vev hv hV hW)
    (fun ℓ l0 _ hV _ hW => WardProof.AngularDerivative.blind S EM h hn hm ℓ l0 hV hW) hV hW P

end GoT
