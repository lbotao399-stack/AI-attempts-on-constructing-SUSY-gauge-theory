import NativeFlow.Fixed
import ActualOldVisibleRetainedPhysicalGrade432
import WeightTurn.Active
import LatticeDag.Ordered.Mean

/-! Same physical released NativeFlow history produces the ONE map R0.
The source column is H.weighted.native, not H.chart.column (the latter
is only a reference coordinate). Original raw placement q→t once,
same prefix/suffix, actual spacings and terminal word/profile units.
The uniform terminal lattice-unit price and physical source population
remain explicit. Native target source-only. -/
noncomputable section
open Filter Topology Set
open LatticeGap LatticeCharacter LatticeDag LatticeDag.Ordered
open LatticeDag.OneMap OrderedIndex ReadingFit WeightTurn
open LevelFlow VisibleFlow NativeFlow
namespace ActualOldVisiblePhysical432

variable {tr : Trajectory}
variable (w : Width) (r q K : ℕ → ℕ) (s : Region)
variable (H : ∀ d i N, s d i N →
    History tr w d (r d) (q d) (q d + 2*K d) N)

def actualNativePhysicalColumns432 : Columns := fun d =>
  { toFun := fun v i N => if h : s d i N then (H d i N h).weighted.native v else 0
    map_add' := by
      intro v u
      funext i N
      split <;> simp only [Pi.add_apply,map_add,zero_add]
    map_smul' := by
      intro c v
      funext i N
      split <;> simp only [Pi.smul_apply,map_smul,smul_zero] }

theorem actualNativePhysicalColumns_at432
    (d i N : ℕ) (h : s d i N) (v : Label) :
    actualNativePhysicalColumns432 w r q K s H d v i N =
      (H d i N h).weighted.native v := by
  unfold actualNativePhysicalColumns432
  exact dif_pos h

theorem actualPhysicalHistory_turnTests432 {d i N : ℕ} (hs : s d i N)
    (start : ActualOrigin (H d i N hs).initial)
    (after : ∀ S ∈ (H d i N hs).after, Nonempty (ActualIncoming S))
    (words : levelWords (H d i N hs).terminal d)
    (spin : spinTest (H d i N hs).terminal d) :
    PhysicalTurn (H d i N hs) :=
  ⟨actualOrigin_startTest _ start, fun S h =>
    let ⟨R⟩ := after S h
    actualIncoming_layerTest S R, words,(reflection_iff words).mpr spin⟩

/-- The actual lattice-unit row in the terminal map before restoring
both profile and raw word units. Native History.value uses exactly
this returned row; raw initialFactor already in H.weighted.fit. -/
def actualNativeTerminalUnits432 {d i N : ℕ} (hs : s d i N) (v : Label) :
    Rows Field Unit d :=
  (mesh tr (q d)^4)⁻¹ •
    (path Unit (H d i N hs).after).symm ((H d i N hs).weighted.fit v)

/-- Actual per-coordinate lattice-unit price (the b_N profile factor
is retained here). The native per-word physical multiplier supplies
the exact shift of powers of a_N, not a reference-chart bound. -/
def actualNativeTerminalUnitCost432 : Prop :=
  ∀ d v, PureWeight d v → ∀ γ l, ∀ ε > 0, ∃ C : ℝ,
    ∀ i N (hs : s d i N),
      (w.b N : ℝ)^(2*γ.length) *
      ‖coeff l (emit (pack (H d i N hs).terminal d) d
        (actualNativeTerminalUnits432 w r q K s H hs v) γ)‖ ≤
      C * tr.a N ^ (-ε-(d:ℝ)/2)

theorem actualNativePhysicalColumns_priced432
    (hDegree : ∀ d i N (hs : s d i N), degreeTest (H d i N hs).terminal d)
    (hCost : actualNativeTerminalUnitCost432 w r q K s H) :
    Priced tr s (actualNativePhysicalColumns432 w r q K s H) := by
  intro d v hv
  constructor
  · intro i N hs γ
    rw [actualNativePhysicalColumns_at432 w r q K s H d i N hs v]
    exact (H d i N hs).weighted.filtration (hDegree d i N hs) v γ
  · intro γ l ε hε
    obtain ⟨C,hC⟩ := hCost d v hv γ l ε hε
    refine ⟨C,fun i N hs => ?_⟩
    rw [actualNativePhysicalColumns_at432 w r q K s H d i N hs v]
    rw [(H d i N hs).weighted.value]
    change ‖LatticeDag.Symmetry.coeffL l (out tr w N (H d i N hs).terminal d
      (actualNativeTerminalUnits432 w r q K s H hs v) γ)‖ ≤ _
    rw [word_price]
    have hmul := mul_le_mul_of_nonneg_right (hC i N hs)
      (Real.rpow_nonneg (tr.a_pos N).le ((γ.length:ℝ)+(wordWeight l:ℝ)/2))
    calc
      _ = ((w.b N:ℝ)^(2*γ.length) *
          ‖coeff l (emit (pack (H d i N hs).terminal d) d
            (actualNativeTerminalUnits432 w r q K s H hs v) γ)‖) *
          tr.a N ^ ((γ.length:ℝ)+(wordWeight l:ℝ)/2) := by ring
      _ ≤ _ := hmul
      _ = _ := by rw [mul_assoc,← Real.rpow_add (tr.a_pos N)]; congr 1 <;> ring

theorem actualNativeBuildSameHistoryMap432
    (B : Label →ₗ[ℂ] Raw) (hB : Lift B) (hRelease : Release s)
    (hTurn : ∀ d i N (hs : s d i N), PhysicalTurn (H d i N hs))
    (hDegree : ∀ d i N (hs : s d i N), degreeTest (H d i N hs).terminal d)
    (hCost : actualNativeTerminalUnitCost432 w r q K s H) :
    ∃ R : Renormalization tr,
      fam R = combine (switched s (actualNativePhysicalColumns432 w r q K s H) B) ∧
      Fixed R w r q K := by
  obtain ⟨R,hR,_⟩ := WeightTurn.build
    (actualNativePhysicalColumns_priced432 w r q K s H hDegree hCost) hB
  refine ⟨R,hR,?_⟩
  intro d
  filter_upwards [hRelease d] with i hi
  filter_upwards [hi] with N hs
  let A := H d i N hs
  refine ⟨A,hTurn d i N hs,?_⟩
  intro k
  let v := roster d k
  have hv : PureWeight d v := roster_pure d k
  apply (NativeFlow.integrated_iff A.weighted (hTurn d i N hs).rotates.1 hv).mpr
  have hAt : fam R v i N = A.weighted.native v :=
    (realized hR d v hv i N hs).trans
      (actualNativePhysicalColumns_at432 w r q K s H d i N hs v)
  change fam R v - repeatRow (A.weighted.native v) ∈ NullTwist.kernelAt tr i N
  have hz : (fam R v - repeatRow (A.weighted.native v)) i N = 0 := by
    change fam R v i N - A.weighted.native v = 0
    rw [hAt,sub_self]
  intro γ U x
  simp [hz]

end ActualOldVisiblePhysical432
