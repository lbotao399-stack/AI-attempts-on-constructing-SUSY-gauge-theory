import XuGap.SliceClock

/-!
# Simple approximations to a bounded time group

The last grid point is included. In particular a spectral atom at
the right endpoint stays at the endpoint in every approximation.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S : JointSpectrum H)

theorem phase_mesh_error (t x y : ℝ) :
    ‖timePhase x t - timePhase y t‖ ≤ 2 * ‖t‖ * ‖x-y‖ := by
  have h : timePhase x t = timePhase y t * timePhase (t*(x-y)) 1 := by
    unfold timePhase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have a := phaseSlope_mul one_ne_zero (t*(x-y))
  rw [Complex.ofReal_one,inv_one,one_mul] at a
  rw [h,← mul_sub_one,norm_mul,timePhase_norm,one_mul,← a,norm_mul,
    Complex.norm_real,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_right (phaseSlope_le _ _) (by positivity)

variable {j : ℕ} (b : SliceClock j)

def SliceClock.bin (n : ℕ) (p : FourMomentum) := ⌊((n:ℝ)+1)*(b.value p - j)⌋₊

def SliceClock.node (j n i : ℕ) : ℝ :=
  j + (min i (n+1) : ℕ) / ((n:ℝ)+1)

theorem SliceClock.bin_le (n : ℕ) (p : FourMomentum) : b.bin n p ≤ n+1 := by
  have h : b.value p - j ≤ 1 := by linarith [(b.bounds p).2]
  have e : ((n:ℝ)+1)*(b.value p-j) ≤ (↑(n+1:ℕ) : ℝ) := by
    push_cast
    exact mul_le_of_le_one_right (by positivity) h
  exact (Nat.floor_mono e).trans_eq (Nat.floor_natCast _)

theorem SliceClock.node_mem (j n i : ℕ) :
    SliceClock.node j n i ∈ Icc (j:ℝ) (j+1) := by
  unfold SliceClock.node
  refine ⟨le_add_of_nonneg_right (by positivity),add_le_add_left ?_ _⟩
  apply (div_le_one (by positivity)).mpr
  exact_mod_cast min_le_right i (n+1)

theorem SliceClock.bin_near (n : ℕ) (p : FourMomentum) :
    ‖SliceClock.node j n (b.bin n p) - b.value p‖ ≤ 1 / ((n:ℝ)+1) := by
  have hn : 0 < (n:ℝ)+1 := by positivity
  have hb : 0 ≤ b.value p-j := sub_nonneg.mpr (b.bounds p).1
  have hu := Nat.floor_le (mul_nonneg hn.le hb)
  have hv := Nat.lt_floor_add_one (((n:ℝ)+1)*(b.value p-j))
  rw [SliceClock.node,min_eq_left (b.bin_le n p),Real.norm_eq_abs,abs_le]
  unfold SliceClock.bin
  constructor
  · field_simp
    rw [div_le_div_iff_of_pos_right hn]
    linarith
  · field_simp
    rw [div_le_div_iff_of_pos_right hn]
    linarith

def SliceClock.cell (n i : ℕ) := spectralEvent (b.bin n ⁻¹' {i})

theorem SliceClock.cell_bounded (n i : ℕ) : BoundedSymbol (b.cell n i) := by
  have h : Measurable (b.bin n) :=
    (show Monotone (Nat.floor : ℝ → ℕ) from fun _ _ h => Nat.floor_mono h).measurable.comp
      (measurable_const.mul (b.measurable.sub measurable_const))
  exact spectralEvent_bounded (h (measurableSet_singleton i))

def SliceClock.simple : SimpleEnergy H j where
  size n := n+2
  value := SliceClock.node j
  interval := SliceClock.node_mem j
  proj n i := S.read (b.cell n i)

theorem SliceClock.simple_eval (n : ℕ) (t : ℝ) :
    (b.simple S).wave n t =
    S.read (fun p => timePhase (SliceClock.node j n (b.bin n p)) t) := by
  let f (i : ℕ) (p : FourMomentum) := timePhase (SliceClock.node j n i) t * b.cell n i p
  have he := S.sum_read (Finset.range (n+2)) f (fun i => (b.cell_bounded n i).scale _)
  have hv (p : FourMomentum) : ∑ i ∈ Finset.range (n+2), f i p =
      timePhase (SliceClock.node j n (b.bin n p)) t := by
    have hb : b.bin n p < n+2 := Nat.lt_succ_of_le (b.bin_le n p)
    simp [f,SliceClock.cell,spectralEvent,Set.indicator,mul_ite,hb]
  simp_rw [hv] at he
  rw [he.2,SimpleEnergy.wave,SliceClock.simple]
  exact Finset.sum_congr rfl (fun i _ => (S.scale _ (b.cell_bounded n i)).symm)

#print axioms XuGap.phase_mesh_error
#print axioms XuGap.SliceClock.bin_le
#print axioms XuGap.SliceClock.node_mem
#print axioms XuGap.SliceClock.bin_near
#print axioms XuGap.SliceClock.cell_bounded
#print axioms XuGap.SliceClock.simple_eval

end XuGap
