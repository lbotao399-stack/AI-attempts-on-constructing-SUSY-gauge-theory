import HeatProjection
import LocalBounds.WordPacket

/-!
# A short physical time smear recovers the whole outgoing column
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}

open Compose
open Continuum (Ops Point Sector Motion PointFamily Generators Fields Charges hookTests)
variable {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} {q : Charges g P.grade}
    {O : Set Spacetime} {A B U : Ops D} {p i : Bool}

open Continuum (basis Chart)
variable {T : ℝ} (g : Generators m) (pos : ∀ x : D, 0 ≤ (⟪x,s.energy x⟫_ℂ).re)

def heatTime (m : Motion s) (S : JointSpectrum H) :=
  ∀ u : ℝ, m.U (u • basis 0) = S.U (-u,0)

theorem heat_rows_eq (A : Point s) (hg : S.cut 0 Ω = Ω)
    (time : heatTime m S) (ht : 0 < T) (j : ℕ) (u : ℝ) :
    (heatCuts hg ht).block (heatRows A T) j (T*u) =
      S.read (heatSlice T j) *
        (m.tr ((1+(j:ℝ))*T)).orbit (heatRows A T j) (0+u • basis 0) * S.cut T := by
  rw [heat_motion_block,heatRows,zero_add,heat_point_orbit m A (by positivity),
    ← neg_smul,time,time,neg_neg]

theorem heat_column (A : Point s) (hg : S.cut 0 Ω = Ω)
    (cut : ∀ d, 0 < d → S.cut d = s.P d) (time : heatTime m S) (ht : 0 < T) (f : TimeTest) :
    (heatCuts hg ht).full (heatRows A T) f =
      s.right ht.le (lineOperator g pos A (timeDilate f T) 0) := by
  apply heat_exhaust (S := S) ht
  intro j
  let K := (1+(j:ℝ))*T
  have hk : 0 < K := by unfold K; positivity
  rw [heat_project hg ht (heat_rows_growth cut ht A),
    heat_right_slice cut ht _ j hk,line_cut g pos A _ hk]
  let L := ((ContinuousLinearMap.mul ℂ (H →L[ℂ] H)).flip (S.cut T)).comp
    (ContinuousLinearMap.mul ℂ _ (S.read (heatSlice T j)))
  let G := fun t : ℝ => (m.tr K).orbit (A.block K) (0+t • basis 0)
  have c : Continuous G := ((m.tr K).differentiable _).continuous.comp (by fun_prop :
    Continuous (fun t : ℝ => (0:Spacetime)+t • basis 0))
  have hi : Integrable (fun t => timeDilate f T t • G t) :=
    smear_integrable volume _ c (fun _ => (m.tr K).bound _ _)
  change _ = L (∫ t, timeDilate f T t • G t)
  rw [← L.integral_comp_comm hi,
    ← time_change_scale (fun t => f t • (heatCuts hg ht).block (heatRows A T) j t) ht]
  apply integral_congr_ae
  filter_upwards with u
  rw [timeDilate_apply f ht,map_smul,heat_rows_eq A hg time ht,smul_assoc]
  rfl

theorem heat_line_adjoint (A : Point s) {r : ℝ} (ht : 0 < T)
    {f : TimeTest} (hf : shortSupport r f) :
    (lineOperator g pos (oppositePoint A) (timeDilate f T) 0).dagger =
      lineOperator g pos A (timeDilate hf.dagger T) 0 := by
  have k : Chart.conjugateTest (timeDilate f T) = timeDilate hf.dagger T := by
    ext t
    rw [Chart.conjugate_value,timeDilate_apply f ht,timeDilate_apply hf.dagger ht,
      Complex.real_smul,Complex.real_smul,map_mul,Complex.conj_ofReal]
    rfl
  have h := Chart.pair (Chart.line 0) g pos (A:=oppositePoint A) (B:=A)
    (fun x y => (star_star (A.form x y)).symm) (timeDilate f T)
  rw [k] at h
  apply Subtype.ext
  exact (lineOperator g pos (oppositePoint A) (timeDilate f T) 0).pair.unique h

#print axioms XuGap.EnergyUnits.heat_rows_eq
#print axioms XuGap.EnergyUnits.heat_column
#print axioms XuGap.EnergyUnits.heat_line_adjoint

end EnergyUnits
end XuGap
