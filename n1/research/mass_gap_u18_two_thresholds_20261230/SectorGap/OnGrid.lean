import SectorGap.BareRunning
import SectorGap.ZeroFamily

/-!
# A family at common cutoff, with unit derivative and only one small period

The increasing periods and shrinking spacings are those of the
original notes. The running inverse coupling is independent of i.
Going up one period agrees exactly with one finer cutoff at a
translated physical parameter, also for a nonconstant remainder.
-/

noncomputable section
open Filter Topology Set LatticeGap LatticeDag.Energy
namespace SectorGap.BareRunning.Schedule
variable (s : Schedule)

def tr (x : ℝ) : Trajectory where
  a N := 1 / (32 * 3 ^ s.j * 3 ^ N)
  a_pos N := by positivity
  a_lim := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/3)
      (by norm_num : (1:ℝ)/3 < 1)).const_mul (1 / (32 * 3 ^ s.j))
    rw [mul_zero] at h
    exact h.congr (fun N => by rw [one_div_pow]; field_simp)
  side i := 3 ^ i
  side_lim := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  lattice i N :=
    ⟨32 * 3 ^ (s.j + i + N),
      (by norm_num : 2 ≤ 32 * 1).trans (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by norm_num))),
      ⟨16 * 3 ^ (s.j + i + N),by ring⟩⟩
  lattice_side i N := by
    push_cast
    rw [pow_add,pow_add]
    field_simp
    ring
  β _ N := s.base N + max x 0
  β_nonneg i N := add_nonneg (s.base_pos N).le (le_max_right _ _)
  β_run i := (s.limit (max x 0)).congr (fun N => by rw [time_eq])
  m _ _ := 0
  m_nonneg _ _ := le_rfl
  m_lim i K := by simp

theorem massless (x : ℝ) : (s.tr x).Massless := fun _ _ => rfl

def family : CouplingFamily where
  lo := 0
  hi := 2*s.cost
  lt := mul_pos (by norm_num) s.cost_pos
  tr := s.tr
  a_common _ _ := rfl
  side_common _ _ := rfl
  rate := by
    refine ⟨1,one_pos,1,fun i N x hx y hy _ => ?_⟩
    change 1 * (y-x) ≤ (s.base N + max y 0) - (s.base N + max x 0) ∧
      (s.base N + max y 0) - (s.base N + max x 0) ≤ 1 * (y-x)
    rw [max_eq_left hx.1,max_eq_left hy.1]
    constructor <;> linarith

theorem fits : s.family.lo + s.cost < s.family.hi := by
  change 0 + s.cost < 2*s.cost
  linarith [s.cost_pos]

theorem lattices : Lattices s.family s.j 1 :=
  ⟨one_pos,fun N => by rw [one_mul]; rfl,fun _ => rfl⟩

theorem at_real (i N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (s.family.tr x).β i N = s.base N + x :=
  congrArg (s.base N + ·) (max_eq_left hx)

theorem shift : LatticeOpen.ShiftBounds s.family 1 1 s.cost := by
  intro i N x hx
  have m : 0+s.cost ≤ x := hx.1
  have p : 0 ≤ x := by linarith [s.cost_pos]
  rw [s.at_real _ _ (by linarith : 0 ≤ x-s.cost),s.at_real _ _ p,s.at_real _ _ p]
  constructor <;> linarith [s.step_bound N,increment]

theorem same_size (i N : ℕ) :
    (s.family.tr s.family.lo).size (i+1) N = (s.family.tr s.family.lo).size i (N+1) := by
  change 32 * 3 ^ (s.j + (i+1) + N) = 32 * 3 ^ (s.j + i + (N+1))
  rw [show s.j + (i+1) + N = s.j + i + (N+1) by omega]

def offset (N : ℕ) := s.base (N+1) - s.base N

theorem translated (i N : ℕ) {x : ℝ} (hx : x ∈ Icc (s.family.lo+s.cost) s.family.hi) :
    x - s.offset N ∈ Icc (x-s.cost) x ∧
    (s.family.tr x).β (i+1) N = (s.family.tr (x-s.offset N)).β i (N+1) := by
  have m : 0+s.cost ≤ x := hx.1
  have k : 0 ≤ s.offset N ∧ s.offset N ≤ s.cost :=
    ⟨increment.le.trans (s.step_bound N).1,(s.step_bound N).2⟩
  refine ⟨⟨by linarith,by linarith⟩,?_⟩
  rw [s.at_real _ _ (by linarith : 0 ≤ x),s.at_real _ _ (by linarith : 0 ≤ x-s.offset N)]
  unfold offset
  ring

def drive : ZeroGrid.Drive s.family where
  R := 16*s.cost
  pos := mul_pos (by norm_num) s.cost_pos
  lo := le_rfl
  hi := by change 2*s.cost ≤ 16*s.cost/8; linarith
  b _ N z := (s.base N:ℂ) + z
  hol _ _ := (differentiable_const _).add differentiable_id |>.differentiableOn
  cont _ _ := (continuous_const.add continuous_id).continuousOn
  actual i N x hx := by rw [s.at_real i N (show 0 ≤ x from hx.1),Complex.ofReal_add]

theorem rate : s.drive.Rate := by
  refine ⟨1,fun i N z _ => ?_⟩
  have d : HasDerivAt (s.drive.b i N) 1 z := (hasDerivAt_id z).const_add (s.base N:ℂ)
  rw [d.deriv,norm_one]

end SectorGap.BareRunning.Schedule

#print axioms SectorGap.BareRunning.Schedule.massless
#print axioms SectorGap.BareRunning.Schedule.fits
#print axioms SectorGap.BareRunning.Schedule.lattices
#print axioms SectorGap.BareRunning.Schedule.at_real
#print axioms SectorGap.BareRunning.Schedule.shift
#print axioms SectorGap.BareRunning.Schedule.same_size
#print axioms SectorGap.BareRunning.Schedule.translated
#print axioms SectorGap.BareRunning.Schedule.rate
