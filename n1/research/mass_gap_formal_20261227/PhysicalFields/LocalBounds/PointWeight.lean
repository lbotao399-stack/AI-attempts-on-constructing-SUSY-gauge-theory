import LocalBounds.OddPacket
import LocalBounds.BoostWindow

/-!
The input is the boost weight of a point form on the common core.
Covariance of every small energy compression and its adjoint then
follow from the actual motion, without a separate band covariance law.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose Spectral
open Continuum

set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4300

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}

variable {X : Type*} [MeasurableSpace X] {η : Measure X} {S : Model H η}
    {Λ W : Type*} [AddCommGroup W] [Module ℝ W] {t : Continuum.Tests W}
    {F : Continuum.PointFamily m Λ} {b : ContDiffBump (0:ℝ)} {a c : Λ}
    {B : Boosts S} {j : ℝ} {n : Spatial} {e : ℝ}

def Compose.pointWeight (U : Spatial → ℝ → H ≃ₗᵢ[ℂ] H) (n : Spatial)
    (j : ℝ) (A : Point s) : Prop :=
  ∀ e ∈ Ioc (0:ℝ) 1, ∀ u v u' v' : D, U n e u = (u':H) → U n e v = (v':H) →
    A.form u v = packetWeight j e * A.form u' v'

theorem Compose.dual_weight {U : Spatial → ℝ → H ≃ₗᵢ[ℂ] H}
    (h : pointWeight U n j (F.point a)) : pointWeight U n j (F.point (F.dual a)) := by
  intro e he u v u' v' hu hv
  rw [F.conjugate,F.conjugate,h e he v u v' u' hv hu,map_mul,weight_conjugate]

theorem Compose.dual_block (F : PointFamily m Λ) (a : Λ) (he : 0 < e) :
    star ((F.point a).block e) = (F.point (F.dual a)).block e := by
  ext v
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
    Point.matrix _ he,F.conjugate,← Point.matrix _ he,inner_conj_symm]

theorem Compose.weight_matrix (g : Generators m) (B : Boosts S)
    (action : ∀ x, m.U x = S.U (-x)) (hn : ‖n‖ = 1)
    {A : Point s} (h : pointWeight B.V n j A) (he : e ∈ Ioc (0:ℝ) 1)
    {d : ℝ} (hd : 1 ≤ d) (u v : H) :
    ⟪u,A.block e v⟫_ℂ = packetWeight j e *
      ⟪B.V n e (s.P e u), A.block d (B.V n e (s.P e v))⟫_ℂ := by
  have h₀ := zero_lt_one.trans_le hd
  rw [Point.matrix _ he.1,Point.matrix _ h₀]
  exact h e he _ _ _ _ (boost_low_physical g B action hn he hd u).symm
    (boost_low_physical g B action hn he hd v).symm

theorem Compose.weight_block (g : Generators m) (B : Boosts S)
    (action : ∀ x, m.U x = S.U (-x)) (hn : ‖n‖ = 1)
    {A : Point s} (h : pointWeight B.V n j A) (he : e ∈ Ioc (0:ℝ) 1)
    {d : ℝ} (hd : 1 ≤ d) (v : H) :
    A.block e v = packetWeight j e •
      s.P e (B.V n (1/e) (A.block d (B.V n e (s.P e v)))) := by
  apply ext_inner_left ℂ
  intro u
  rw [weight_matrix g B action hn h he hd,inner_smul_right,
    ← s.cut.hermitian e he.1.le,inverse_boost_inner B hn he.1]

theorem Compose.weight_column (g : Generators m) (B : Boosts S)
    (action : ∀ x, m.U x = S.U (-x)) (vac : ∀ e, 0 < e → B.V Timelike.north e s.Ω = (s.Ω:H))
    {A : Point s} (h : pointWeight B.V Timelike.north j A) (he : e ∈ Ioc (0:ℝ) 1) :
    A.block e s.Ω = pointPacket B A 1 j e := by
  rw [weight_block g B action north_unit h he (by norm_num : (1:ℝ) ≤ 2*1),s.fix he.1.le,vac e he.1]
  unfold pointPacket
  rw [one_mul]

#print axioms XuGap.Compose.dual_weight
#print axioms XuGap.Compose.dual_block
#print axioms XuGap.Compose.weight_matrix
#print axioms XuGap.Compose.weight_block
#print axioms XuGap.Compose.weight_column
end XuGap
