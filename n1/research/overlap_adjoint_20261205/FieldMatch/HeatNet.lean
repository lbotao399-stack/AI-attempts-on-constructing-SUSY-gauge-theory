import HeatGraph

/-!
# The physical diamond gives simultaneous approximation and measurement at every energy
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
variable {r R T : ℝ}

def heatRegion (φ : Fields m hookTests Λ) (R : ℝ) : Set (H →L[ℂ] H) :=
  insert φ.grade.Γ (φ.reducers (diamond 0 R))

theorem heat_measure (φ : Fields m hookTests Λ) (χ : Charges g φ.grade)
    (cyc : φ.EnergyCyclic) (locality : strong_local φ) (ward : local_variation φ χ)
    (cut : ∀ d, 0 < d → S.cut d = s.P d) : heatMeasured S s.Ω (heatRegion φ) D3.measurementCost := by
  intro T r ht hr band B hb _ _ hn
  rw [cut T ht]
  exact D3.small_region (Compose.charge_units χ) (domain_of_sector s χ.physical χ.time.symm _)
    (polyNet φ χ cyc locality ward) 0 ht.le hr band
    (Fields.mem_bounded.mpr fun L hl => hb L (Or.inr hl)) (hb _ (Or.inl rfl)) hn

theorem heat_truncation (loc : P.Local g q.positive hookTests)
    (h : heatAt P q (diamond 0 r) p A) (hr : r < R) (v : D) {a : ℝ} (ha : 0 < a) :
    ∃ B : H →L[ℂ] H, D3.EvenLocal (heatRegion (P.build g q.positive hookTests loc) R)
      (B * adjoint B) ∧ ‖(A.act v:H) - B v‖ ≤ a ∧
      ‖adjoint B s.Ω - (A.dagger.act s.Ω:H)‖ ≤ a := by
  let φ := P.build g q.positive hookTests loc
  let σ : ℝ := if p then -1 else 1
  have e : (σ:ℂ) = gradePhase true p := by cases p <;> simp [gradePhase,σ]
  have par (x : D) : P.grade.core (A.act x) = (σ:ℂ) • A.act (P.grade.core x) := by
    rw [e]
    exact congrArg (fun U : Ops D => U.act x) (heat_grade h)
  have pair (x y : D) : ⟪(A.dagger.act x:H),(y:H)⟫_ℂ = ⟪(x:H),(A.act y:H)⟫_ℂ := by
    have k := A.dagger.pair x y
    rwa [A.involution] at k
  obtain ⟨B,_,_,hb,hv,hz⟩ := D5.homogeneous_approximation A.act A.dagger.act P.grade.core
    P.grade.Γ σ P.grade.self (fun _ => rfl) par pair (φ.reducers (diamond 0 R))
    (fun L hl z hz =>
      let k := Fields.commutant.mp hl
      ⟨heat_graph loc h hr k z hz,heat_graph loc h hr (heat_comm_adj k) z hz⟩)
    v s.Ω ha
  exact ⟨B,hb,hv,hz⟩

theorem heat_right (loc : P.Local g q.positive hookTests)
    (h : heatAt P q (diamond 0 r) p A) (hr : r < R) (ht : 0 ≤ T) :
    heatApprox (s.P T) s.Ω (heatRegion (P.build g q.positive hookTests loc) R)
      (s.right ht A) (A.dagger.act s.Ω:H) := by
  intro x a ha
  exact heat_truncation loc h hr (s.cut.core ht x) ha

#print axioms XuGap.EnergyUnits.heat_measure
#print axioms XuGap.EnergyUnits.heat_truncation
#print axioms XuGap.EnergyUnits.heat_right

end EnergyUnits
end XuGap
