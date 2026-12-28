import SeparatedDerivative

/-!
# Bilinearity of the separated product on each positive-time chart
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges)

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z₀ : ContinuumSector J L ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {φ : V} (C : MultipletChart Z₀ F) {d e : ℝ}

variable {x : FourMomentum}

theorem sep_left (v v' w : V) (a b : ℂ) (hx : x.1 ≠ 0) (d : ℝ) :
    sep_order C x d (a • v - b • v') w =
      a • sep_order C x d v w - b • sep_order C x d v' w := by
  have h := ((cross_limit C v w x hx d).const_smul a).sub
    ((cross_limit C v' w x hx d).const_smul b)
  refine tendsto_nhds_unique (cross_limit C _ _ x hx d) (h.congr' ?_)
  filter_upwards with e
  simp only [Pi.sub_apply,Pi.smul_apply,cross_expansion,map_sub,map_smul,
    sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm]

theorem sep_right (v w w' : V) (a b : ℂ) (hx : x.1 ≠ 0) (d : ℝ) :
    sep_order C x d v (a • w - b • w') =
      a • sep_order C x d v w - b • sep_order C x d v w' := by
  have h := ((cross_limit C v w x hx d).const_smul a).sub
    ((cross_limit C v w' x hx d).const_smul b)
  refine tendsto_nhds_unique (cross_limit C _ _ x hx d) (h.congr' ?_)
  filter_upwards with e
  simp only [Pi.sub_apply,Pi.smul_apply,cross_expansion,map_sub,map_smul,
    sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm]

theorem sep_mixed (v w : V) (hx : x.1 ≠ 0) (d : ℝ) :
    separated_mixed C v w x d = sep_order C x d v w + sep_order C x d w v := by
  have h := (cross_limit C v w x hx d).add (cross_limit C w v x hx d)
  refine tendsto_nhds_unique (mixed_limit C v w x hx d) (h.congr' ?_)
  filter_upwards with e
  simp only [Pi.add_apply,cross_expansion,mixed_expansion,mul_add,add_mul]

def euclidean_velocity (f : Momentum → Op H) (y : FourMomentum) :=
  (-Complex.I/2) • f (jointVector (y.1,0)) - (1/2:ℂ) • f (spaceVector y.2)

theorem mixed_derivative (φ : V) (u : WeylPair) (x y : FourMomentum) (hx : 0 < x.1) (hd : 0 ≤ d) :
    HasDerivAt (fun r : ℝ => separated_mixed C (F.rayCurrent u) φ (x + r • y) d)
      (euclidean_velocity (site_change F (sep_order C x d) φ u) y) 0 := by
  have k := (separated_derivative C (F.rayCurrent u) φ x y hx hd).add
    (separated_derivative C φ (F.rayCurrent u) x y hx hd)
  have eq : euclidean_velocity (site_change F (sep_order C x d) φ u) y =
      (sep_order C x d (euclideanD F y (F.rayCurrent u)) φ -
        sep_order C x d (F.rayCurrent u) (euclideanD F y φ)) +
      (sep_order C x d (euclideanD F y φ) (F.rayCurrent u) -
        sep_order C x d φ (euclideanD F y (F.rayCurrent u))) := by
    simp only [euclideanD,euclidean_velocity,site_change,sep_left C _ _ _ _ _ hx.ne',
      sep_right C _ _ _ _ _ hx.ne',smul_add,smul_sub]
    abel
  rw [eq]
  refine k.congr_of_eventuallyEq ?_
  filter_upwards [positive_time y hx] with t ht
  exact sep_mixed C _ _ ht.ne' d

#print axioms XuGap.EnergyUnits.sep_left
#print axioms XuGap.EnergyUnits.sep_right
#print axioms XuGap.EnergyUnits.sep_mixed
#print axioms XuGap.EnergyUnits.mixed_derivative
end EnergyUnits
end XuGap
