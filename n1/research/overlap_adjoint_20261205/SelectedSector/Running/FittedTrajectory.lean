import SelectedSector.CommonCutoffs
import SelectedSector.MassCriterion
import LatticeGap.Limit

/-! A literal inhabitant of the proposed Trajectory type, conditional
on the physical fits and responses. Periods are allowed to be any
cofinal subsequence. Both mappings below preserve each finite input. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {P : Plateaus} {S : Set ℕ} {D : Delays} (A : Diagonal P S D)

def Diagonal.schedule (i : ℕ → ℕ) (hi : Tendsto i atTop atTop) (x δ κ : ℝ)
    (fit : ℕ → ∀ j, Tuning (A.cut j).oldDepth x δ κ) :
    Schedule atTop (fun _ : ℕ => (atTop : Filter ℕ)) where
  index := i
  large := hi
  mesh := A.cut
  constant := A.constant
  common _ _ := rfl
  depth _ := A.increasing.1.tendsto_atTop
  onset _ := A.onset
  x := x
  δ := δ
  κ := κ
  fit := fit

variable (B : Schedule atTop (fun _ : ℕ => (atTop : Filter ℕ)))

def Schedule.trajectory (h : ∀ i, B.readings i)
    (cost : ∀ r, Tendsto (fun j => (B.mesh j).logCost r) atTop (𝓝 0)) :
    LatticeGap.Trajectory where
  a j := (B.mesh j).spacing
  a_pos j := (B.mesh j).physical.1
  a_lim := (B.limit 0).1
  side i := (3:ℝ)^(B.index i)
  side_lim := B.large_side
  lattice i j := (B.stage i j).reference.geometry
  lattice_side i j := (mul_comm _ _).trans (B.geometry i j)
  β i j := (B.stage i j).reference.beta
  β_nonneg i j := (B.fit i j).bare_pos.le
  β_run i := B.beta_run i 0 (h i)
  m i j := (B.stage i j).mass
  m_nonneg i j := (B.tuned i j).1.le
  m_lim i r := (B.mass_iff i 0 (h i) r).mpr (cost r)

def Diagonal.trajectory (i : ℕ → ℕ) (hi : Tendsto i atTop atTop) (x δ κ : ℝ)
    (fit : ℕ → ∀ j, Tuning (A.cut j).oldDepth x δ κ)
    (h : ∀ t, (A.schedule i hi x δ κ fit).readings t) : LatticeGap.Trajectory :=
  (A.schedule i hi x δ κ fit).trajectory h A.rapid

theorem Schedule.identical (h : ∀ i, B.readings i)
    (cost : ∀ r, Tendsto (fun j => (B.mesh j).logCost r) atTop (𝓝 0)) (i j : ℕ) :
    (B.trajectory h cost).lattice i j = (B.stage i j).reference.geometry ∧
    (B.trajectory h cost).a j = (B.stage i j).reference.spacing ∧
    (B.trajectory h cost).β i j = (B.fit i j).bare ∧
    (B.trajectory h cost).m i j = (B.stage i j).mass ∧
    (B.trajectory h cost).m i j = (B.trajectory h cost).m 0 j :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

#print axioms XuGap.SelectedSector.Diagonal.schedule
#print axioms XuGap.SelectedSector.Schedule.trajectory
#print axioms XuGap.SelectedSector.Diagonal.trajectory
#print axioms XuGap.SelectedSector.Schedule.identical
end XuGap.SelectedSector
