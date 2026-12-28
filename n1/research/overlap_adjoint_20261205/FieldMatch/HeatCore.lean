import HeatLocal

/-!
# The grading and the two restrictions of a regularized commutant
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

open ContinuousLinearMap

theorem heat_grade (h : heatAt P q O p A) :
    P.grade.parityOp * A = gradePhase true p • (A * P.grade.parityOp) := by
  have t : heatTest P q O true P.grade.parityOp := by
    intro a f _
    apply phase_reverse
    apply Subtype.ext
    exact P.grade_smear g q.positive a (hookTests.schwartz f)
  exact phase_reverse (h true _ t (by rwa [P.grade.hermitian]))

theorem heat_average_adj (V : D3.Vacuum H) (B : H →L[ℂ] H) (u v : H) :
    ⟪D3.average V B u,v⟫_ℂ = ⟪u,D3.average V (adjoint B) v⟫_ℂ := by
  have h (T : H →L[ℂ] H) : V.translate T 0 = T := by simp [D3.Vacuum.translate,V.zero]
  rw [← h (D3.average V B),← h (D3.average V (adjoint B)),← inner_conj_symm,
      D3.average_at,D3.average_at,← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have hr : conj (D3.profile.f 0 t) = D3.profile.f 0 t := Complex.conj_ofReal _
  dsimp only
  rw [map_mul,hr,inner_conj_symm]
  simp only [D3.Vacuum.translate,ContinuousLinearMap.mul_apply]
  rw [V.adj,← adjoint_inner_right B]
  have e (y : Spacetime) (a b : H) : ⟪a,V.U y b⟫_ℂ = ⟪V.U (-y) a,b⟫_ℂ := by
    rw [V.adj,neg_neg]
  rw [e _ u]

def heatRestrict {L : H →L[ℂ] H} (h : ∀ v : D, L v ∈ D) : Module.End ℂ D :=
  (L.toLinearMap.comp D.subtype).codRestrict D h

def heatCore {L : H →L[ℂ] H} (h : ∀ v : D, L v ∈ D)
    (k : ∀ v : D, adjoint L v ∈ D) : Ops D :=
  ⟨heatRestrict h,heatRestrict k,fun x y => (adjoint_inner_right L (x:H) (y:H)).symm⟩

theorem heat_restricted {L : H →L[ℂ] H} (loc : P.Local g q.positive hookTests)
    (h : ∀ v : D, (U.act v:H) = L v)
    (comm : ∀ T ∈ (P.build g q.positive hookTests loc).bounded O, Commute L T) :
    heatTest P q O false U := by
  intro a f hf
  rw [show gradePhase (P.parity a) false = 1 by simp [gradePhase],one_smul]
  let Y := P.read g q.positive hookTests a f
  have hy : Y ∈ (P.build g q.positive hookTests loc).generators O :=
    ⟨a,f,hf,P.generator g q.positive hookTests loc a f⟩
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change (Y.act (U.act v):H) = (U.act (Y.act v):H)
  rw [h]
  have u := (Fields.affiliated hy comm).1 _ (Y.on_graph v)
  rw [← h v] at u
  apply s.dense.eq_of_inner_left
  intro w
  have eq := (Y.dual_on_graph w _ _ (Y.on_graph (U.act v))).trans
    (Y.dual_on_graph w _ _ u).symm
  rw [← inner_conj_symm,eq,inner_conj_symm]

#print axioms XuGap.EnergyUnits.heat_grade
#print axioms XuGap.EnergyUnits.heat_average_adj
#print axioms XuGap.EnergyUnits.heat_restricted

end EnergyUnits
end XuGap
