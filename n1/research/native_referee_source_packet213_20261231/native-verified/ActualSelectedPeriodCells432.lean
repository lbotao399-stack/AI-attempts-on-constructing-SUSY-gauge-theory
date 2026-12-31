import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Literal numerical periods of the selected physical MID
lattice; hard-two fine lattice has twice as many sites. The
half-integer common link planes are represented explicitly. -/
namespace TargetReconstruction.Reconstruction.ActualSelected.Periods
open Filter
open scoped Topology
noncomputable section

def d (i : ℕ) : ℝ := (3:ℝ)^i
def spacing (b v : ℕ) : ℝ := 1/(32*(3:ℝ)^(b+v))
def midSide (i b v : ℕ) : ℕ := 32*3^(i+b+v)
def cells (i : ℕ) : ℕ := 2*3^i
def cellSites (b v : ℕ) : ℕ := 16*3^(b+v)

theorem selected_periods (i : ℕ→ℕ) (hi : Tendsto i atTop atTop) :
    Tendsto (fun m=>d (i m)) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<3)).comp hi

theorem selected_periods_strictMono (i : ℕ→ℕ) (hi : StrictMono i) :
    Tendsto (fun m=>d (i m)) atTop atTop :=
  selected_periods i hi.tendsto_atTop

theorem selected_cells (i : ℕ→ℕ) :
    ∃ ell : ℝ,0<ell ∧ ∀ᶠ m in atTop,∃ H : ℕ,d (i m)=2*(H:ℝ)*ell := by
  refine ⟨1/2,by norm_num,Eventually.of_forall fun m=>⟨3^(i m),?_⟩⟩
  simp [d] <;> ring

theorem midSide_cell_count (i b v : ℕ) :
    midSide i b v=cells i*cellSites b v := by
  unfold midSide cells cellSites
  rw [show i+b+v=i+(b+v) by omega,pow_add]
  ring

theorem midSide_physical_period (i b v : ℕ) :
    (midSide i b v:ℝ)*spacing b v=d i := by
  unfold midSide spacing d
  push_cast
  have h : (3:ℝ)^(b+v)≠0 := by positivity
  rw [show i+b+v=i+(b+v) by omega,pow_add]
  field_simp <;> ring

theorem fineSide_physical_period (i b v : ℕ) :
    (2*(midSide i b v:ℝ))*(spacing b v/2)=d i := by
  rw [←midSide_physical_period i b v]
  ring

theorem halfCell_spacing (b v : ℕ) :
    (cellSites b v:ℝ)*spacing b v=1/2 := by
  unfold cellSites spacing
  push_cast
  have h : (3:ℝ)^(b+v)≠0 := by positivity
  field_simp <;> ring

def oddHalfPow : ℕ→ℕ
  | 0=>0
  | v+1=>3*oddHalfPow v+1

theorem pow_three_odd (v : ℕ) : (3:ℕ)^v=2*oddHalfPow v+1 := by
  induction v with
  | zero => rfl
  | succ v ih => rw [pow_succ,ih,oddHalfPow]; ring

/-- All actual cell faces at reference plane k+1/2 and half
cell offsets j remain link planes on every odd refinement. -/
def planeIndex (b v : ℕ) (k j : ℤ) : ℤ :=
  k*(3:ℤ)^v+(oddHalfPow v:ℤ)+j*(cellSites b v:ℤ)

theorem common_link_plane (b v : ℕ) (k j : ℤ) :
    ((k:ℝ)+1/2)*spacing b 0+(j:ℝ)/2 =
      ((planeIndex b v k j:ℤ):ℝ)*spacing b v+spacing b v/2 := by
  have hodd : (3:ℝ)^v=2*(oddHalfPow v:ℝ)+1 := by exact_mod_cast pow_three_odd v
  have hcell := halfCell_spacing b v
  have hratio : (3:ℝ)^v*spacing b v=spacing b 0 := by
    unfold spacing
    rw [Nat.add_zero,pow_add]
    field_simp <;> ring
  unfold planeIndex
  push_cast
  calc
    _ = ((k:ℝ)+1/2)*((3:ℝ)^v*spacing b v)+(j:ℝ)*((cellSites b v:ℝ)*spacing b v) := by
      rw [hratio,hcell]; ring
    _ = _ := by rw [hodd]; ring

/-- The antipodal reflection plane is a member of the same
half-cell lattice, not an independent offset. -/
theorem opposite_link_plane (i b v : ℕ) (k j : ℤ) :
    ((k:ℝ)+1/2)*spacing b 0+(j:ℝ)/2+d i/2 =
      ((planeIndex b v k (j+(3:ℤ)^i):ℤ):ℝ)*spacing b v+spacing b v/2 := by
  rw [←common_link_plane b v k (j+(3:ℤ)^i)]
  unfold d
  push_cast
  ring

/-- In literal physical fine coordinates (y−1)*a/2 these MID
link planes are the even fine sites. -/
theorem fine_site_plane (b v : ℕ) (k j : ℤ) :
    (((2*(planeIndex b v k j+1) : ℤ):ℝ)-1)*(spacing b v/2) =
      ((planeIndex b v k j:ℤ):ℝ)*spacing b v+spacing b v/2 := by
  push_cast
  ring

end
end TargetReconstruction.Reconstruction.ActualSelected.Periods
#print axioms TargetReconstruction.Reconstruction.ActualSelected.Periods.selected_periods
#print axioms TargetReconstruction.Reconstruction.ActualSelected.Periods.selected_cells
#print axioms TargetReconstruction.Reconstruction.ActualSelected.Periods.midSide_physical_period
#print axioms TargetReconstruction.Reconstruction.ActualSelected.Periods.common_link_plane
#print axioms TargetReconstruction.Reconstruction.ActualSelected.Periods.fine_site_plane
