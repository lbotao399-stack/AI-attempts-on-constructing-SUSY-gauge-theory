import LocalBounds.NearBoost
import LocalBounds.LocalLimits
import LocalBounds.OrderedLocal

/-!
# One fixed diamond for both sites down to zero separation

The origin case involves a single field only. No product at
zero separation is introduced.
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


theorem Compose.site_size (p : UniformGradient.Probe L) (hr : r ∈ Icc (0:ℝ) 1) (i : Bool) :
    |sitePosition p.w r i 0| + ‖space (sitePosition p.w r i)‖ ≤ 1 := by
  have hs : ‖space (coordinates p.w)‖ = 1 := by
    rw [← p.unit,EuclideanSpace.norm_eq,EuclideanSpace.norm_eq,Fin.sum_univ_succ (n:=3),p.spatial,
      norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add]
    rfl
  have hx : (coordinates p.w) 0 = 0 := p.spatial
  have plus : sitePosition p.w r false = (r/2) • coordinates p.w := map_smul _ _ _
  have minus : sitePosition p.w r true = -((r/2) • coordinates p.w) := by
    change coordinates (-((r/2) • p.w)) = _
    rw [map_neg,map_smul]
  have hp : 0 ≤ r/2 := div_nonneg hr.1 (by norm_num)
  cases i <;> simp [plus,minus,hx,norm_smul,hs,Real.norm_of_nonneg hp] <;> linarith [hr.2]

theorem Compose.single_inside (F : PointFamily m Λ) (a : Λ) (p : UniformGradient.Probe L)
    (hr : r ∈ Icc (0:ℝ) 1) (i : Bool) (k : ℕ) :
    LinePoly F g pos (diamond 0 2) (F.parity a)
      (siteRead g pos (F.point a) k (sitePosition p.w r i)) := by
  rw [show (2:ℝ) = 1+1 by norm_num]
  exact .read a _ _ (site_inside _ (site_size p hr i) k)

theorem Compose.ordered_inside (F : PointFamily m Λ) (a b : Λ) (p : UniformGradient.Probe L)
    (hr : r ∈ Ioc (0:ℝ) 1) (hab : F.parity a = F.parity b) (k : ℕ) :
    LinePoly F g pos (diamond 0 2) false (orderedWord g pos F a b p.w r k) := by
  have q := LinePoly.prod (single_inside g pos F a p ⟨hr.1.le,hr.2⟩ false k)
    (single_inside g pos F b p ⟨hr.1.le,hr.2⟩ true k)
  rw [hab,Bool.xor_self] at q
  exact q

include unit mul strong motion in
theorem Compose.single_local (p : UniformGradient.Probe L) (hr : r ∈ Icc (0:ℝ) 1)
    (i : Bool) (ha : F.parity a = false) (wt : spinWeight T (rayAxis p.spinor) j (F.point a)) :
    (fun e => (m.tr e).orbit ((F.point a).block e) (sitePosition p.w r i)) ∈
      localLimits g pos F T (rayAxis p.spinor) j 2 (F.point a).order := by
  let W := fun k => siteRead g pos (F.point a) k (sitePosition p.w r i)
  have growth := site_whole g pos (F.point a) (sitePosition p.w r i)
  refine ⟨W,(F.point a).cost,fun k => ⟨growth.1,fun e he => (growth.2 e he).2 k⟩,?_,
    single_boost g pos T unit mul strong motion p (F.point a) wt i r,
    fun e he => site_cut_limit g pos (F.point a) he _⟩
  intro k
  exact ha ▸ single_inside g pos F a p hr i k

include unit mul strong motion in
theorem Compose.origin_local (p : UniformGradient.Probe L)
    (ha : F.parity a = false) (wt : spinWeight T (rayAxis p.spinor) j (F.point a)) :
    (F.point a).block ∈ localLimits g pos F T (rayAxis p.spinor) j 2 (F.point a).order := by
  have h := single_local g pos T unit mul strong motion p (r:=0) ⟨le_rfl,zero_le_one⟩ false ha wt
  simpa only [sitePosition,Bool.false_eq_true,if_false,zero_div,zero_smul,map_zero,Translations.origin]
    using h

#print axioms XuGap.Compose.site_size
#print axioms XuGap.Compose.single_inside
#print axioms XuGap.Compose.ordered_inside
#print axioms XuGap.Compose.single_local
#print axioms XuGap.Compose.origin_local
end XuGap
