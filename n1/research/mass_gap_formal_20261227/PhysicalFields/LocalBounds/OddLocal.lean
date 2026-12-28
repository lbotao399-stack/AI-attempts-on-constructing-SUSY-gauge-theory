import LocalBounds.OddTime
import LocalBounds.SpatialRead
import LocalBounds.TimeLine

/-!
Odd locality is proved on the common smooth core and then paired
against the vacuum.  Only the time-smeared, uncut columns enter.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose Spectral
open Continuum

set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4300

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}

variable {X : Type*} [MeasurableSpace X] {η : Measure X} {S : Model H η}
    {Λ W : Type*} [AddCommGroup W] [Module ℝ W] {t : Continuum.Tests W}
    {F : Continuum.PointFamily m Λ} {b : ContDiffBump (0:ℝ)} {a c : Λ}
    (g : Generators m) (pos : ∀ v : D, 0 ≤ (⟪v,s.energy v⟫_ℂ).re)

def Compose.localColumn (A : Point s) (b : ContDiffBump (0:ℝ)) : H :=
  (lineOperator g pos A (timeBump b) 0).act s.Ω

theorem Compose.line_vacuum (A : Point s) (f : TimeTest) (x : Spacetime) :
    m.U (-x) ((lineOperator g pos A f 0).act s.Ω) =
      ((lineOperator g pos A f x).act s.Ω : H) := by
  have z (v : D) : m.move 0 v = v := by
    apply Subtype.ext
    change m.U 0 v = (v:H)
    rw [m.zero,ContinuousLinearMap.one_apply]
  have e : m.move x s.Ω = s.Ω := Subtype.ext (ground_fixed g x)
  have v : (lineOperator g pos A f 0).act s.Ω = Temporal.smear g pos A f s.Ω := by
    apply ext_inner_left ℂ
    intro u
    have h := time_inner_translate g pos A f 0 u s.Ω
    rw [z,z] at h
    exact h.symm
  rw [v]
  change (m.move (-x) (Temporal.smear g pos A f s.Ω) : H) = _
  apply congrArg (fun w : D => (w:H))
  apply ext_inner_left ℂ
  intro u
  have h := time_inner_translate g pos A f x u s.Ω
  rw [e] at h
  change ⟪(u:H),m.U (-x) (Temporal.smear g pos A f s.Ω)⟫_ℂ = _
  rw [← m.unitary,ContinuousLinearMap.adjoint_inner_right]
  exact h

theorem Compose.bump_line_pair (F : PointFamily m Λ) (a : Λ) (x : Spacetime)
    (b : ContDiffBump (0:ℝ)) :
    CoreAdjoint ((Temporal.atPoint g pos (F.point a) x).smear (timeBump b))
      ((Temporal.atPoint g pos (F.point (F.dual a)) x).smear (timeBump b)) := by
  have eq : Chart.conjugateTest (timeBump b) = timeBump b := by
    ext u
    rw [Chart.conjugate_value]
    exact Complex.conj_ofReal _
  have h := Chart.pair (Chart.line x) g pos (F.conjugate a) (timeBump b)
  rw [eq] at h
  exact h

theorem Compose.bump_diamond (b : ContDiffBump (0:ℝ)) (x : Spacetime) (u : ℝ)
    (h : timeBump b u ≠ 0) : x + u • Continuum.basis 0 ∈ diamond x b.rOut := by
  have hs : u ∈ Function.support (b.normed volume) := by
    intro hb
    apply h
    change (b.normed volume u : ℂ) = 0
    rw [hb,Complex.ofReal_zero]
  rw [b.support_normed_eq,Metric.mem_ball,dist_zero_right] at hs
  have hz : space (Continuum.basis 0) = 0 := by
    ext i
    change Continuum.basis 0 i.succ = 0
    simp [Continuum.basis]
  change |(x + u • Continuum.basis 0) 0 - x 0| +
    ‖space (x + u • Continuum.basis 0) - space x‖ < _
  rw [map_add,map_smul,hz]
  simpa [Continuum.basis] using hs

theorem Compose.odd_line_vacuum (loc : F.Local g pos t)
    (ha : F.parity a = true) (hc : F.parity c = true) (x y : Spacetime)
    (sep : Apart (diamond x b.rOut) (diamond y b.rOut)) :
    ⟪m.U (-x) (localColumn g pos (F.point a) b),
      m.U (-y) (localColumn g pos (F.point c) b)⟫_ℂ +
    ⟪m.U (-y) (localColumn g pos (F.point (F.dual c)) b),
      m.U (-x) (localColumn g pos (F.point (F.dual a)) b)⟫_ℂ = 0 := by
  unfold localColumn
  simp only [line_vacuum g pos]
  let T (i : Λ) (z : Spacetime) := (Temporal.atPoint g pos (F.point i) z).smear (timeBump b)
  have p : CoreAdjoint (T a x) (T (F.dual a) x) := bump_line_pair g pos F a x b
  have q : CoreAdjoint (T (F.dual c) y) (T c y) := by
    have h : CoreAdjoint (T c y) (T (F.dual c) y) := bump_line_pair g pos F c y b
    intro u v
    rw [← inner_conj_symm,← h,inner_conj_symm]
  have k := time_line_local g pos t F loc (diamond_open _ _) (diamond_open _ _) sep
    (F.dual a) c x y (timeBump b) (timeBump b) (bump_diamond b x) (bump_diamond b y)
  rw [F.parity_dual,ha,hc] at k
  have e : T (F.dual a) x (T c y s.Ω) = -(T c y (T (F.dual a) x s.Ω)) := by
    simpa only [gradePhase, Bool.and_self, if_true, LinearMap.smul_apply,neg_one_smul,
      Module.End.mul_apply] using DFunLike.congr_fun k s.Ω
  change ⟪T a x s.Ω,T c y s.Ω⟫_ℂ + ⟪T (F.dual c) y s.Ω,T (F.dual a) x s.Ω⟫_ℂ = 0
  rw [p,q,e,inner_neg_right,neg_add_cancel]

#print axioms XuGap.Compose.line_vacuum
#print axioms XuGap.Compose.bump_line_pair
#print axioms XuGap.Compose.bump_diamond
#print axioms XuGap.Compose.odd_line_vacuum
end XuGap
