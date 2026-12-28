import LocalBounds.OddClosure

/-!
Start with finite-dimensional rotation covariance of the point
forms on common vectors.  The opposite representation on the adjoint
fields is derived by conjugation.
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

attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}

variable {X : Type*} [MeasurableSpace X] {η : Measure X} {S : Model H η}
    {Λ W : Type*} [AddCommGroup W] [Module ℝ W] {t : Continuum.Tests W}
    {F : Continuum.PointFamily m Λ} {b : ContDiffBump (0:ℝ)} {a c : Λ}
    {A : Rotations S SU2} {n : ℕ} {k : SU2} {l : Fin n → Λ} {z : Fin n → ℂ}

def Compose.turnsPoint (F : PointFamily m Λ) (U : H ≃ₗᵢ[ℂ] H) (a : Λ)
    (l : Fin n → Λ) (z : Fin n → ℂ) : Prop :=
  ∀ u v u' v' : D, U u = (u':H) → U v = (v':H) →
    (F.point a).form u v = ∑ i, z i * (F.point (l i)).form u' v'

def Compose.oddMultiplet (F : PointFamily m Λ) (A : Rotations S SU2) (a : Λ) : Prop :=
  ∀ k, ∃ (n : ℕ) (l : Fin n → Λ) (z : Fin n → ℂ),
    (∀ i, F.parity (l i) = true) ∧ turnsPoint F (A.V k) a l z

theorem Compose.turns_dual {U : H ≃ₗᵢ[ℂ] H} (h : turnsPoint F U a l z) :
    turnsPoint F U (F.dual a) (fun i => F.dual (l i)) (fun i => conj (z i)) := by
  intro u v u' v' hu hv
  rw [F.conjugate,h v u v' u' hv hu,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul,F.conjugate]

omit [CompleteSpace H] in
theorem Compose.rotation_low (A : Rotations S SU2) (k : SU2) (d : ℝ) (v : H) :
    S.P d (A.V k v) = A.V k (S.P d v) :=
  A.projection k v (show MeasurableSet (low d) from measurableSet_le measurable_fst measurable_const)

theorem Compose.rotation_column_sum (g : Generators m) (B : Boosts S)
    (action : ∀ x, m.U x = S.U (-x)) (vac : A.V k s.Ω = (s.Ω:H))
    (h : turnsPoint F (A.V k) a l z) {d : ℝ} (hd : 0 < d) :
    A.V k ((F.point a).block d s.Ω) = ∑ i, z i • (F.point (l i)).block d s.Ω := by
  apply ext_inner_left ℂ
  intro u
  obtain ⟨v,rfl⟩ := (A.V k).surjective u
  rw [LinearIsometryEquiv.inner_map_map,Point.matrix _ hd,inner_sum]
  have hc : A.V k (s.cut.core hd.le v) = (s.cut.core hd.le (A.V k v) : H) := by
    change A.V k (s.P d v) = s.P d (A.V k v)
    rw [physical_cut g B action hd.le,rotation_low]
  have hv : A.V k (s.cut.core hd.le s.Ω) = (s.cut.core hd.le s.Ω : H) := by
    change A.V k (s.P d s.Ω) = s.P d s.Ω
    rw [s.fix hd.le,vac]
  rw [h _ _ _ _ hc hv]
  exact Finset.sum_congr rfl fun i _ => by rw [inner_smul_right,Point.matrix _ hd]

theorem Compose.rotation_average (B : Boosts S) {d : ℝ} (hd : 0 ≤ d)
    (A : Rotations S SU2) (k : SU2) (b : ContDiffBump (0:ℝ)) (v : H) :
    timeAverage b (B.flow hd).U (A.V k v) =
      A.V k (timeAverage b (B.flow hd).U v) := by
  let u := B.flow hd
  let V := (A.V k).toContinuousLinearEquiv.toContinuousLinearMap
  have eq (t : ℝ) : S.T (t,0) (A.V k (S.P d v)) = A.V k (S.T (t,0) (S.P d v)) := by
    rw [A.cov,turn,map_zero]
  rw [timeAverage_apply b u.cont,timeAverage_apply b u.cont]
  change _ = V _
  rw [← V.integral_comp_comm (timeAverage_integrable b (u.cont.clm_apply continuous_const))]
  apply integral_congr_ae
  filter_upwards with t
  simp only [← Complex.coe_smul,map_smul]
  congr 1
  change S.L d (t,0) (A.V k v) = A.V k (S.L d (t,0) v)
  simp only [Model.L,ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,rotation_low,map_add,map_sub,eq]

theorem Compose.rotation_local_columns (g : Generators m)
    (pos : ∀ v : D, 0 ≤ (⟪v,s.energy v⟫_ℂ).re) (B : Boosts S)
    (action : ∀ x, m.U x = S.U (-x)) (vac : A.V k s.Ω = (s.Ω:H))
    (h : turnsPoint F (A.V k) a l z) (b : ContDiffBump (0:ℝ)) :
    A.V k (localColumn g pos (F.point a) b) =
      ∑ i, z i • localColumn g pos (F.point (l i)) b := by
  refine tendsto_nhds_unique (s.exhaust _) ((s.exhaust _).congr' ?_)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd
  have h₀ : (0:ℝ) < d := by exact_mod_cast hd
  have comm (v : H) : s.P d (A.V k v) = A.V k (s.P d v) := by
    rw [physical_cut g B action h₀.le,rotation_low]
  have avg (i : Λ) : s.P d (localColumn g pos (F.point i) b) =
      timeAverage b (B.flow h₀.le).U ((F.point i).block d s.Ω) :=
    (point_time_flow g pos B action h₀ (F.point i) b).symm
  simp only [comm,avg,map_sum,map_smul,← rotation_average B,rotation_column_sum g B action vac h h₀]

theorem Compose.multiplet_rotates (g : Generators m)
    (pos : ∀ v : D, 0 ≤ (⟪v,s.energy v⟫_ℂ).re) (B : Boosts S)
    (action : ∀ x, m.U x = S.U (-x)) (vac : ∀ k, A.V k s.Ω = (s.Ω:H))
    (h : oddMultiplet F A a) (b : ContDiffBump (0:ℝ)) :
    oddRotates g pos F A b (localColumn g pos (F.point a) b)
      (localColumn g pos (F.point (F.dual a)) b) := by
  intro k
  obtain ⟨n,l,z,ho,ht⟩ := h k
  apply subset_closure
  refine ⟨n,l,z,ho,?_⟩
  exact Prod.ext (rotation_local_columns g pos B action (vac k) ht b)
    (rotation_local_columns g pos B action (vac k) (turns_dual ht) b)

#print axioms XuGap.Compose.turns_dual
#print axioms XuGap.Compose.rotation_low
#print axioms XuGap.Compose.rotation_column_sum
#print axioms XuGap.Compose.rotation_average
#print axioms XuGap.Compose.rotation_local_columns
#print axioms XuGap.Compose.multiplet_rotates
end XuGap
