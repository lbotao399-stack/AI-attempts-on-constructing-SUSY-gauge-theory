import SectorGap.DiskMoment
import SectorGap.GaugeCollar
import SectorGap.GridEnergy

/-!
# Two positive zero-coupling laws, with the original boundary conditions

Both laws use exactly one copy of the base links. The bound on the
action of the antiperiodic law follows from the original admission
theorem. The magnetic law retains the lift and embed maps throughout.
-/

noncomputable section
open MeasureTheory LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Energy
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualU1GaugeContinuityU01
open scoped Matrix.L2OpNorm

namespace SectorGap.DiskGauge
variable {n : ℕ} [NeZero n]

def spinAction (U : Config n) : ℝ :=
  ∑ x : Site n, ∑ μ : Fin 4, ∑ ν : Fin 4,
    if μ < ν then traceReal (plaquette U x μ ν) / 2 else 0

theorem continuous_spin : Continuous (spinAction (n := n)) := by
  unfold spinAction
  refine continuous_finset_sum _ fun x _ => continuous_finset_sum _ fun μ _ =>
    continuous_finset_sum _ fun ν _ => ?_
  by_cases h : μ < ν
  · simp only [if_pos h]
    exact (traceReal_continuous.comp (plaquette_continuous x μ ν)).div_const _
  · simp only [if_neg h]
    exact continuous_const

theorem spin_range {U : Config n} (h : gaugeDensity 0 U ≠ 0) :
    |spinAction U - Gauge.center n| ≤ Gauge.radius n := by
  have cell (x : Site n) (μ ν : Fin 4) (ord : μ < ν) :
      1 - 1/28800 ≤ traceReal (plaquette U x μ ν) / 2 ∧
        traceReal (plaquette U x μ ν) / 2 ≤ 1 := by
    have k := actual_plaquette_admitted 0 U h x μ ν ord
    have sq := mul_self_lt_mul_self (norm_nonneg _) k
    have lo := sq_nonneg ‖(1:Mat2) - plaquette U x μ ν‖
    rw [← pow_two, ← plaquette_group_matrix, fundamental_chord_sq] at sq
    rw [← plaquette_group_matrix, fundamental_chord_sq] at lo
    rw [← plaquette_group_matrix]
    constructor <;> linarith
  have count (r : ℝ) :
      (∑ _x : Site n, ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then r else 0) =
        r * (6 * (n:ℝ)^4) := by
    simp only [Gauge.planes]
    norm_num [Site]
    <;> ring
  have bounds : (1-1/28800) * (6 * (n:ℝ)^4) ≤ spinAction U ∧
      spinAction U ≤ 1 * (6 * (n:ℝ)^4) := by
    rw [← count _, ← count 1]
    unfold spinAction
    constructor
    · refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun μ _ =>
        Finset.sum_le_sum fun ν _ => ?_
      split
      · next o => exact (cell x μ ν o).1
      · exact le_rfl
    · refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun μ _ =>
        Finset.sum_le_sum fun ν _ => ?_
      split
      · next o => exact (cell x μ ν o).2
      · exact le_rfl
  rw [abs_le,Gauge.center,Gauge.radius]
  constructor <;> linarith [bounds.1,bounds.2]

def spinWeight (U : Config n) : ℝ := ((gaugeDensity 0 U : ℂ) * vacuum U 0).re

def spin (g : Geometry) : DiskTail.Law (Config g.n) where
  μ := linkMeasure g.n
  w := spinWeight
  Y U := spinAction U - Gauge.center g.n
  R := Gauge.radius g.n
  iw := Complex.reCLM.integrable_comp (XuGap.actualU1_vacuum_integrable ⟨g,1,one_pos,0,le_rfl⟩)
  pos U := XuGap.actualU2_original_vacuum_weight_re_nonneg ⟨g,1,one_pos,0,le_rfl⟩ U
  cont := continuous_spin.sub continuous_const
  bound U h := spin_range (by intro k; exact h (by simp [spinWeight,k]))

def flux (g : Geometry) : DiskTail.Law (Config g.n) where
  μ := linkMeasure g.n
  w := Gauge.neutral g.n
  Y U := Gauge.action U - Gauge.center g.n
  R := Gauge.radius g.n
  iw := Gauge.neutral_integrable g.n
  pos := Gauge.neutral_pos g
  cont := Gauge.action_cont.sub continuous_const
  bound U h := Gauge.narrow (β := 0) (by intro k; exact h (by simp [Gauge.neutral,Gauge.base,k]))

/-- The two choices of plaquette use the same algebra, even for complex β. -/
theorem product (P : Site n → Fin 4 → Fin 4 → Mat2) (β : ℂ) :
    (∏ x : Site n, ∏ μ : Fin 4, ∏ ν : Fin 4, if μ < ν then weightC β (P x μ ν) else 1) =
      Complex.exp (β * ((∑ x : Site n, ∑ μ : Fin 4, ∑ ν : Fin 4,
        if μ < ν then traceReal (P x μ ν) / 2 else 0 : ℝ) : ℂ)) *
        ((∏ x : Site n, ∏ μ : Fin 4, ∏ ν : Fin 4,
          if μ < ν then plaquetteWeight 0 (P x μ ν) else 1 : ℝ) : ℂ) := by
  simp only [Complex.ofReal_sum,Complex.ofReal_prod,Finset.mul_sum,Complex.exp_sum]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun μ _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ν _ => ?_
  split_ifs
  · simp [weightC,plaquetteWeight,div_mul_eq_mul_div,mul_div_assoc]
  · simp

def scale (n : ℕ) (W β : ℂ) := Complex.exp (-W + β * Gauge.center n)

/-- Re-centering the actual density, with the common scalar W. -/
theorem center_eq (W β : ℂ) (S : ℝ) (q : ℂ) :
    scale n W β * (Complex.exp (β * ((S - Gauge.center n : ℝ) : ℂ)) * q) =
      Complex.exp (-W) * (Complex.exp (β * S) * q) := by
  rw [scale,← mul_assoc,← mul_assoc,← Complex.exp_add,← Complex.exp_add,Complex.ofReal_sub,
    show -W + β * Gauge.center n + β * ((S:ℂ) - Gauge.center n) = -W + β * S by ring]

theorem spin_eq (g : Geometry) (W β : ℂ) :
    (spin g).exactValue (scale g.n W β) β = Complex.exp (-W) * zA g.n β := by
  unfold DiskTail.Law.exactValue zA
  rw [← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only
  rw [product (plaquette U),mul_assoc (Complex.exp (β * _))]
  have im : ((gaugeDensity 0 U : ℂ) * vacuum U 0).im = 0 :=
    XuGap.actualU2_original_vacuum_weight_im_zero ⟨g,1,one_pos,0,le_rfl⟩ U
  have e : ((spin g).w U : ℂ) = (gaugeDensity 0 U : ℂ) * vacuum U 0 :=
    Complex.ext rfl im.symm
  rw [e]
  exact center_eq W β (spinAction U) _

theorem flux_eq (g : Geometry) (W β : ℂ) :
    (flux g).exactValue (scale g.n W β) β = Complex.exp (-W) * zP g.n β := by
  unfold DiskTail.Law.exactValue zP
  rw [← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only
  rw [product (fun x => plaquette (Magnetic.lift U) (Magnetic.embed x)),
    mul_assoc (Complex.exp (β * _))]
  have e : ((flux g).w U : ℂ) =
      (Magnetic.gaugeDensity 0 U : ℂ) * Magnetic.berezin U 0 1 :=
    Complex.ext rfl (PhysicalSector.magnetic_density g 0 U).2.symm
  rw [e]
  exact center_eq W β (Gauge.action U) _

end SectorGap.DiskGauge

#print axioms SectorGap.DiskGauge.continuous_spin
#print axioms SectorGap.DiskGauge.spin_range
#print axioms SectorGap.DiskGauge.product
#print axioms SectorGap.DiskGauge.center_eq
#print axioms SectorGap.DiskGauge.spin_eq
#print axioms SectorGap.DiskGauge.flux_eq
