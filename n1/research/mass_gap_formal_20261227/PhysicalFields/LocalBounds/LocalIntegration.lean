import LocalBounds.BandLaw
import LocalBounds.DiagonalCuts
import LocalBounds.WilsonClosure

/-!
# Wilson integration of local, boost-homogeneous words

Only the ambient evaluation maps have a common energy estimate.
Their inputs need no uniform constant, even near the collision.
The boost law is recovered on finite bands and then on the full domain.
-/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ENNReal ComplexConjugate
namespace XuGap
open Compose Spectral Asymptotics
open Continuum

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 135000
set_option maxRecDepth 4300

attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}

variable {Λ W : Type*} [AddCommGroup W] [Module ℝ W] {t : Continuum.Tests W}
    {F : Continuum.PointFamily m Λ} {b : ContDiffBump (0:ℝ)} {a c : Λ}
    (g : Generators m) (pos : ∀ v : D, 0 ≤ (⟪v,s.energy v⟫_ℂ).re)

local notation "lo" => 𝓝[>] (0:ℝ)

variable (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    {n : Spatial} {j : ℝ} {L : Finset UniformGradient.Chart} {v : ℂ}

variable {r e j' : ℝ} {x y : Spacetime} {U : D ≃ₗᵢ[ℂ] D}

local notation "OpH" => H →L[ℂ] H
variable {R M N : ℝ} {d d' : ℕ} {P Q : ℕ → Ops D} {A B : Ops D}


variable {X : ℝ → H →L[ℂ] H} {Y : ℕ → ℝ → H →L[ℂ] H}
    {K : ℝ} {p : ℕ}

include unit mul strong motion in
theorem Compose.local_diagonal (hn : ‖n‖ = 1)
    (seq : ∀ i, Y i ∈ localLimits g pos F T n j R d)
    (hK : 0 ≤ K) (bnd : ∀ i e, 0 < e → ‖Y i e‖ ≤ K * (1+e)^p)
    (lim : ∀ e, 0 < e → Tendsto (fun i => Y i e) atTop (𝓝 (X e))) :
    X ∈ localLimits g pos F T n j R (max (d+1) p) := by
  obtain ⟨W,hW,loc,a⟩ := diagonal_cuts g pos T seq hK bnd lim
  have law := band_law_limit T (fun i => local_band_law g pos T (seq i)) lim
  have wt := band_to_spin g pos T unit mul strong motion hn hW law a
  exact ⟨W,1+K,fun i => ⟨hW.1,fun e he => (hW.2 e he).2 i⟩,loc,
    spin_to_word T m hW wt,a⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedSpace ℝ E] [CompleteSpace E]

include unit mul strong motion in
theorem Compose.wilson_local (hn : ‖n‖ = 1)
    (cut : ℝ → E →L[ℂ] OpH) (hK : 0 ≤ K) (bound : ∀ e, 0 < e → ‖cut e‖ ≤ K * (1+e)^p)
    (fp : FinitePart) (A : WilsonWord E)
    (h : ∀ t, 0 ≤ t → (fun e => cut e (A.field t)) ∈ localLimits g pos F T n j R d) :
    (fun e => cut e (A.integrated fp)) ∈ localLimits g pos F T n j R (max (d+1) p) := by
  let L : E →ₗ[ℂ] (ℝ → OpH) :=
    { toFun a e := cut e a
      map_add' x y := funext fun e => map_add (cut e) x y
      map_smul' z x := funext fun e => map_smul (cut e) z x }
  let N := (localLimits g pos F T n j R d).comap L
  have incl : A.integrated fp ∈ closure (N : Set E) := wilson_closure fp A N h
  obtain ⟨x,hx,lim⟩ := mem_closure_iff_seq_limit.mp incl
  let C := ‖A.integrated fp‖ + 1
  have hC : 0 ≤ C := by unfold C; positivity
  obtain ⟨k,hk⟩ := eventually_atTop.1
    (lim.norm.eventually (ge_mem_nhds (show ‖A.integrated fp‖ < C by unfold C; linarith)))
  refine local_diagonal g pos T unit mul strong motion hn
    (Y:=fun i e => cut e (x (i+k))) (fun i => hx (i+k)) (mul_nonneg hK hC) ?_ ?_
  · intro i e he
    refine ((cut e).le_of_opNorm_le (bound e he) _).trans ?_
    rw [mul_right_comm K C]
    exact mul_le_mul_of_nonneg_left (hk (i+k) (Nat.le_add_left _ _)) (by positivity)
  · intro e he
    exact ((cut e).continuous.tendsto _).comp (lim.comp (tendsto_add_atTop_nat k))

#print axioms XuGap.Compose.local_diagonal
#print axioms XuGap.Compose.wilson_local
end XuGap
