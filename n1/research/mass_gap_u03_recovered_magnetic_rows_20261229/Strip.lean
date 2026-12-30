import Recovered.MovingRead
import Recovered.Roof

/-! Both truncated readings before either common pressure is inserted. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
open XuGap.MagneticFock947
open Filter Topology MeasureTheory
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualStationaryReflectedGraphRegistration948
open XuGap.ActualMagneticGraphProjector
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {p : PatchChoice} {S : MagneticScales} {d : Caps}
variable {a r J D e W b : ℝ} {U V : Config S.n}
variable {t : Scale p S d a r J D e W} {z : Table d S.n a}
variable {q : U ∈ patch (reference p.s.ε S.n) ((S.n:ℝ)⁻¹^4)}
variable {h : V ∈ patch 1 ((S.n:ℝ)⁻¹^2)}
open XuGap.NativePTransitions947 (Mat)
open scoped Matrix.L2OpNorm
variable {G B β : ℝ}
variable {g : Law p.s S d} {k : ℕ}
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {L : Micro S} {δ η : ℝ}
variable {Y : Readings t z g k} {T : Chain L.side S.n}
variable {ρ σ θ : ℝ}
variable {x₀ : Sight p} {ε : ℝ} {f₁ f₂ : C(UnitBox,ℝ)}
structure Mark (t : Scale p S d a r J D e W) (z : Table d S.n a)
    (k : ℕ) (q : U ∈ patch (reference p.s.ε S.n) ((S.n:ℝ)⁻¹^4)) where
  stencils : List Stencil
  normalized : normalizedTest stencils
  paths : shortList stencils S.x D
  mass : stencilMass stencils ≤ J
  words : Increments S.n
  control : NormalTerms (pairBand t z q k) p.D p.s stencils
    (gridProbe S.n 0 (3^p.j)) (gridProbe S.n Real.pi (3^p.j)) words e

structure Plain (t : Scale p S d a r J D e W) (z : Table d S.n a)
    (k : ℕ) (h : V ∈ patch 1 ((S.n:ℝ)⁻¹^2)) where
  words : WordSum S.n
  control : wordCost (vacuumRadius (flatBand t z h k) vacuumD) words ≤
    W*((S.n:ℝ)^4*(unitGrowth S.x/S.x))

def firstAmount (S : MagneticScales) := S.weight * (S.reduced * (1/64))

def lastAmount (d : Caps) := roof (vacuumB (budgetPrice d) 1)

theorem first_pos (S : MagneticScales) : 0 < firstAmount S :=
  mul_pos S.weight_pos (mul_pos S.reduced_pos (by norm_num))

theorem last_pos (d : Caps) : 0 < lastAmount d := roof_pos _

def Mark.amount (M : Mark t z k q) (j : ℕ) :=
  let i := selected t z q k
  S.weight * (wordRead (pairFrame t z q k).T (fourColumns i.left i.right)
    (M.words.source j)).re

def Plain.amount (M : Plain t z k h) (j : ℕ) :=
  (vacuumPart (flatFrame t z h k).T M.words j).re

theorem mark_lower (M : Mark t z k q) (i : Direction t z q k) (j : ℕ) :
    S.reduced * (1/64) ≤
      (wordRead (pairFrame t z q k).T (fourColumns i.left i.right) (M.words.source j)).re := by
  let L := pairFrame t z q k
  obtain ⟨small,short,good⟩ := fits_budget (pairBand t z q k)
    (pair_band t z q k).1 t.pair.length M.paths M.mass
  have h₀ := i.axes.left
  have h₁ := i.axes.right
  have b := uniform_marked p.p.le (p.loops _ U q) t.pair.terminal.timed q L.order M.normalized
    (probe_unit S.n 0 (3^p.j)) (probe_unit S.n Real.pi (3^p.j)) M.control small short h₀
    (graph_partner _ h₀) h₁ (graph_partner _ h₁) i.axes.un ((fieldJ_norm _).trans i.axes.un)
    i.axes.vn ((fieldJ_norm _).trans i.axes.vn) j
  rw [creation_exact _ _ h₀.2 h₁.2] at b
  obtain ⟨y,o,v⟩ := signed_error (reading_sign L.T L.order) (by norm_num : (0:ℝ) ≤ 1/64)
    (b.trans (mul_le_mul_of_nonneg_left good (determinant_nonnegative L.order)))
  exact (frame_product t z q k i o).trans_eq (congrArg Complex.re v.symm)

theorem absolute_pair (M : Mark t z k q) (j : ℕ) : firstAmount S ≤ M.amount j :=
  mul_le_mul_of_nonneg_left (mark_lower M _ j) S.weight_pos.le

theorem absolute_empty (M : Plain t z k h) (j : ℕ) :
    0 < M.amount j ∧ M.amount j ≤ lastAmount d := by
  have b := M.control.trans t.empty.small
  have o := (flatFrame t z h k).order
  have f := flat_check t z h k
  exact ⟨(half_pos (flat_volume_pos _)).trans_le (vacuum_part_gap f o b j),
    (Complex.re_le_norm _).trans (vacuum_roof f o b j)⟩

#print axioms XuGap.MagneticGrid.Recovered.Mark
#print axioms XuGap.MagneticGrid.Recovered.Plain
#print axioms XuGap.MagneticGrid.Recovered.firstAmount
#print axioms XuGap.MagneticGrid.Recovered.lastAmount
#print axioms XuGap.MagneticGrid.Recovered.first_pos
#print axioms XuGap.MagneticGrid.Recovered.last_pos
#print axioms XuGap.MagneticGrid.Recovered.Mark.amount
#print axioms XuGap.MagneticGrid.Recovered.Plain.amount
#print axioms XuGap.MagneticGrid.Recovered.mark_lower
#print axioms XuGap.MagneticGrid.Recovered.absolute_pair
#print axioms XuGap.MagneticGrid.Recovered.absolute_empty

end XuGap.MagneticGrid.Recovered
end
