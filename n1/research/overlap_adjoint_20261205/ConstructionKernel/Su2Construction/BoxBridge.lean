import Su2Construction.BoxSite
import Su2Construction.WordLift

/-! Across two boxes the comparison is an actual linear map, lifted to
the full exterior algebra. The reverse map recovers every local test.
The map is not required to be invertible on the rest of the large box. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000

open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied

variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}

open Torus
variable {n k : ℕ} [NeZero n]

variable {d b l : ℕ} [NeZero l] {x y : CoverSite}

theorem project_slot_injective (hn : 2*d < n) {i j : CoverSlot}
    (hi : inCube d i.1) (hj : inCube d j.1) (h : projectSlot n i = projectSlot n j) :
    i = j :=
  Prod.ext (project_injective hn hi hj (congrArg Prod.fst h)) (congrArg (fun t : Slot n => t.2) h)

theorem bridge_basis (hn : 2*d < n) (i : CoverSlot) (hi : inCube d i.1) :
    bridgeRow d n l (boxRow n i) = boxRow l i := by
  have h : ∃ j : CoverSlot, inCube d j.1 ∧ projectSlot n j = projectSlot n i := ⟨i,hi,rfl⟩
  have he := project_slot_injective hn h.choose_spec.1 hi h.choose_spec.2
  change Pi.single _ _ ᵥ* Matrix.of (bridgeEntry d n l) = _
  rw [Matrix.single_vecMul]
  change liftSign n i.1 • bridgeEntry d n l (projectSlot n i) = _
  rw [bridgeEntry,dif_pos h,he,smul_smul,sign_sq,one_smul]

theorem boxVector.bridge {v : BoxVector} (hv : boxVector d v)
    (r s : FixedRegulator) (hr : 2*d < r.geometry.n) (hs : 2*d < s.geometry.n)
    (U : r.gaugeConfig) (V : s.gaugeConfig) (ha : agreesIn d U V) :
    bridgeRow d r.geometry.n s.geometry.n (v r U) = v s V := by
  induction hv with
  | basis i hi => exact bridge_basis hr i hi
  | zero => exact map_zero _
  | add _ _ ha hb => simp only [Pi.add_apply,map_add,ha,hb]
  | smul h _ ih => rw [map_smul,ih,h r s hr hs U V ha]

theorem bridge_blade {I J : Type} (T : Test I →ₗ[ℂ] Test J) (f : Fin k → Test I) :
    ExteriorAlgebra.map T (blade f) = blade (fun i => T (f i)) := by
  induction k with
  | zero => simp [blade,ExteriorAlgebra.ιMulti_apply]
  | succ k ih =>
    rw [blade_head,map_mul,blade_head,ih]
    simp only [gen,ExteriorAlgebra.map_apply_ι]

theorem boxTest.bridge {P : BoxTest} (hP : boxTest d P)
    (r s : FixedRegulator) (hr : 2*d < r.geometry.n) (hs : 2*d < s.geometry.n)
    (U : r.gaugeConfig) (V : s.gaugeConfig) (ha : agreesIn d U V) :
    ExteriorAlgebra.map (bridgeRow d r.geometry.n s.geometry.n) (P r U) = P s V := by
  induction hP with
  | zero => exact map_zero _
  | add _ _ hx hy => simp only [Pi.add_apply,map_add,hx,hy]
  | word c v hc hv =>
    simp only [insertion,map_smul,bridge_blade,hc r s hr hs U V ha,
      fun i => (hv i).bridge r s hr hs U V ha]

theorem boxTest.recover {P : BoxTest} (hP : boxTest d P)
    (r s : FixedRegulator) (hr : 2*d < r.geometry.n) (hs : 2*d < s.geometry.n)
    (U : r.gaugeConfig) (V : s.gaugeConfig) (ha : agreesIn d U V) :
    ExteriorAlgebra.map (bridgeRow d s.geometry.n r.geometry.n)
      (ExteriorAlgebra.map (bridgeRow d r.geometry.n s.geometry.n) (P r U)) = P r U := by
  rw [hP.bridge r s hr hs U V ha]
  exact hP.bridge s r hs hr V U (fun x hx j => (ha x hx j).symm)

end XuGap.Su2Construction
end
