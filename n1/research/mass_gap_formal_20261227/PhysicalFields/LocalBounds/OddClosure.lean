import LocalBounds.OddLocal

/-!
Take the norm closure of *pairs* of columns.  A finite linear
combination uses the conjugate coefficients on the adjoint side.
Each rotation is allowed its own approximation.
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

attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}

variable {X : Type*} [MeasurableSpace X] {η : Measure X} {S : Model H η}
    {Λ W : Type*} [AddCommGroup W] [Module ℝ W] {t : Continuum.Tests W}
    {F : Continuum.PointFamily m Λ} {b : ContDiffBump (0:ℝ)} {a c : Λ}
    (g : Generators m) (pos : ∀ v : D, 0 ≤ (⟪v,s.energy v⟫_ℂ).re)

def Compose.oddColumns (F : PointFamily m Λ) (b : ContDiffBump (0:ℝ)) : Set (H × H) :=
  {p | ∃ (n : ℕ) (a : Fin n → Λ) (c : Fin n → ℂ), (∀ i, F.parity (a i) = true) ∧
    p = (∑ i, c i • localColumn g pos (F.point (a i)) b,
         ∑ i, conj (c i) • localColumn g pos (F.point (F.dual (a i))) b)}

theorem Compose.odd_columns_local (loc : F.Local g pos t) (x y : Spacetime)
    (sep : Apart (diamond x b.rOut) (diamond y b.rOut))
    {p q : H × H} (hp : p ∈ oddColumns g pos F b) (hq : q ∈ oddColumns g pos F b) :
    ⟪m.U (-x) p.1,m.U (-y) q.1⟫_ℂ + ⟪m.U (-y) q.2,m.U (-x) p.2⟫_ℂ = 0 := by
  obtain ⟨n,a,c,ha,rfl⟩ := hp
  obtain ⟨l,d,k,hd,rfl⟩ := hq
  simp only [map_sum,map_smul,sum_inner,inner_sum,inner_smul_left,inner_smul_right,
    starRingEnd_apply,star_star,Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin l)))
    (t := (Finset.univ : Finset (Fin n))),← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j _
  have v := odd_line_vacuum g pos loc (ha i) (hd j) x y sep
  linear_combination star (c i) * k j * v

theorem Compose.odd_closure_local (loc : F.Local g pos t) (x y : Spacetime)
    (sep : Apart (diamond x b.rOut) (diamond y b.rOut)) {p q : H × H}
    (hp : p ∈ closure (oddColumns g pos F b)) (hq : q ∈ closure (oddColumns g pos F b)) :
    ⟪m.U (-x) p.1,m.U (-y) q.1⟫_ℂ + ⟪m.U (-y) q.2,m.U (-x) p.2⟫_ℂ = 0 := by
  let f := fun u v : H × H =>
    ⟪m.U (-x) u.1,m.U (-y) v.1⟫_ℂ + ⟪m.U (-y) v.2,m.U (-x) u.2⟫_ℂ
  have ha (u) : IsClosed {v | f u v = 0} :=
    isClosed_eq (by unfold f; fun_prop) continuous_const
  have hb (v) : IsClosed {u | f u v = 0} :=
    isClosed_eq (by unfold f; fun_prop) continuous_const
  refine closure_minimal (s := oddColumns g pos F b) ?_ (hb q) hp
  intro u hu
  refine closure_minimal (s := oddColumns g pos F b) ?_ (ha u) hq
  exact fun _ hv => odd_columns_local g pos loc x y sep hu hv

def Compose.oddRotates (F : PointFamily m Λ) (A : Rotations S SU2)
    (b : ContDiffBump (0:ℝ)) (ψ adj : H) : Prop :=
  ∀ h, (A.V h ψ, A.V h adj) ∈ closure (oddColumns g pos F b)

theorem Compose.shell_local (loc : F.Local g pos t) (action : ∀ x, m.U x = S.U (-x))
    {A : Rotations S SU2} {ψ adj : H} (h : oddRotates g pos F A b ψ adj) :
    shellLocal A ψ adj (2*b.rOut) := by
  intro u v x y hxy
  simp only [spatial_motion action]
  have sep : Apart (diamond (merge (0,x)) b.rOut) (diamond (merge (0,y)) b.rOut) := by
    apply diamonds_spacelike
    change b.rOut + b.rOut + |(0:ℝ)-0| < ‖x-y‖
    rw [sub_zero,abs_zero,add_zero,← two_mul,norm_sub_rev]
    exact hxy
  exact odd_closure_local g pos loc _ _ sep (h u) (h v)

#print axioms XuGap.Compose.odd_columns_local
#print axioms XuGap.Compose.odd_closure_local
#print axioms XuGap.Compose.shell_local
end XuGap
