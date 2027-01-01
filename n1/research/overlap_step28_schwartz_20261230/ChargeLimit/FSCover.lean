import ChargeLimit.FSCube

/-! After division by the period, each interior point belongs to the physical AP domain eventually. Exterior points eventually stay out. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FiniteScreen

open Annulus (axis index cell boxes lead)
open Screening (mesh mesh_pos)
open Propagator (label momentum)
open VectorLoop (unitDir)
open Infrared (curve rad ratio omega)
variable {i j : Fin 4} {r s t h C D : ℝ} {x y u v : Space}
variable {N : ℕ+} {k : Lattice N}

lemma balanced {N : ℕ+} (y : ℝ) (hy : |y| ≤ (N.val:ℝ)/2 - 1) :
    label (⌊y⌋ : ZMod N.val) = ⌊y⌋ := by
  have hh := Propagator.level_range (⌊y⌋ : ZMod N.val)
  unfold Propagator.level at hh
  have hq : (-(N.val:ℝ) : ℝ) < ⌊y⌋ - (label (⌊y⌋ : ZMod N.val) : ℝ) ∧
      (⌊y⌋ : ℝ) - label (⌊y⌋ : ZMod N.val) < N.val := by
    obtain ⟨hl,hu⟩ := abs_le.mp hy
    constructor <;> linarith [Int.floor_le y,Int.lt_floor_add_one y]
  have hk : -(N.val:ℤ) < ⌊y⌋ - label (⌊y⌋ : ZMod N.val) ∧
      ⌊y⌋ - label (⌊y⌋ : ZMod N.val) < N.val := by exact_mod_cast hq
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N.val).mp
    (Propagator.label_mod (⌊y⌋ : ZMod N.val))
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  omega

lemma period_pos (N : ℕ+) : (0:ℝ) < N.val := by exact_mod_cast N.pos

lemma room {t : ℝ} (ht : 0 < t) : ∀ᶠ N : ℕ+ in atTop, 1 ≤ (N.val:ℝ) * t := by
  filter_upwards [real_top.eventually (eventually_ge_atTop (1/t))] with N h
  exact (div_le_iff₀ ht).mp h

lemma open_eventually (hx : x ∈ openCube) :
    ∀ᶠ N : ℕ+ in atTop, (N.val:ℝ) • x ∈ boxes N := by
  have hv : ∀ᶠ N : ℕ+ in atTop, ∀ i, 1 ≤ (N.val:ℝ) * (1/2 - |x i|) :=
    Filter.eventually_all.mpr fun i => room (sub_pos.mpr (hx i))
  filter_upwards [hv] with N hN
  let y := (N.val:ℝ) • x
  refine mem_iUnion.mpr ⟨fun i => (⌊y i⌋ : ZMod N.val),?_⟩
  intro i _
  have hy : |y i| ≤ (N.val:ℝ)/2 - 1 := by
    rw [show y i = (N.val:ℝ)*x i from rfl,abs_mul,abs_of_pos (period_pos N)]
    linarith [hN i]
  change y i ∈ Ico (label (⌊y i⌋ : ZMod N.val) : ℝ) _
  simp only [balanced _ hy]
  exact ⟨Int.floor_le _,Int.lt_floor_add_one _⟩

lemma outside_eventually (hx : x ∉ closedCube) :
    ∀ᶠ N : ℕ+ in atTop, (N.val:ℝ) • x ∉ boxes N := by
  obtain ⟨a,ha⟩ := not_forall.mp hx
  have hh := room (sub_pos.mpr (not_le.mp ha))
  filter_upwards [hh] with N hN
  intro h
  obtain ⟨k,hk⟩ := mem_iUnion.mp h
  have hr := abs_le.mp (Annulus.center_bounds k a).2
  change -((N.val:ℝ)/2) ≤ (label (k a) : ℝ)+1/2 ∧
    (label (k a) : ℝ)+1/2 ≤ N.val/2 at hr
  have he := Annulus.inside hk a
  rw [PiLp.smul_apply,smul_eq_mul] at he
  have hu : |(N.val:ℝ) * x a| ≤ N.val/2 + 1/2 := abs_le.mpr (by constructor <;> linarith)
  rw [abs_mul,abs_of_pos (period_pos N)] at hu
  linarith

end ChargeLimit.FiniteScreen
