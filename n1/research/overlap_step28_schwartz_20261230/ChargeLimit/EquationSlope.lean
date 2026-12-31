import ChargeLimit.EquationTurn

/-! Differentiating a smooth observable along either oriented flow. -/

noncomputable section
open Paper Matrix MeasureTheory Complex
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Equation
variable {N : ℕ+} {r : Bool} {x : Lattice N} {i : Fin 4} {a : Fin 3}

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {f : GaugeField N → V}

theorem path (h : Smooth f) (r : Bool) (e : Edge N) (a : Fin 3) (φ : V →ₗ[ℂ] ℂ) :
    ∃ D : GaugeField N → ℂ, Continuous D ∧
      ∀ U, HasDerivAt (fun t => φ (f (turn r e a t U))) (D U) 0 := by
  obtain ⟨D,c,d⟩ := (mirror_smooth h r).path e a φ
  exact ⟨_,c.comp (mirror_cont r),fun U => d _⟩

variable [Module.Finite ℂ V]

def diff (r : Bool) (e : Edge N) (a : Fin 3) (f : GaugeField N → V)
    (U : GaugeField N) : V :=
  linkSlope e a (fun U => f (mirror r U)) (mirror r U)

theorem diff_slope (h : Smooth f) (r : Bool) (e : Edge N) (a : Fin 3) (U : GaugeField N) :
    Slope (fun t => f (turn r e a t U)) (diff r e a f U) :=
  (mirror_smooth h r).slope e a _

lemma diff_eq (h : Smooth f) {e : Edge N} {U : GaugeField N} {v : V}
    (d : Slope (fun t => f (turn r e a t U)) v) : diff r e a f U = v :=
  (mirror_smooth h r).slope_eq d

lemma diff_zero (h : Smooth f) {e : Edge N} {U : GaugeField N}
    (d : ∀ t, f (turn r e a t U) = f U) : diff r e a f U = 0 := by
  refine diff_eq h fun φ => ?_
  simp only [d,map_zero]
  exact hasDerivAt_const _ _

lemma diff_cont (h : Smooth f) (r : Bool) (e : Edge N) (a : Fin 3) (φ : V →ₗ[ℂ] ℂ) :
    Continuous (fun U => φ (diff r e a f U)) := by
  obtain ⟨D,c,d⟩ := path h r e a φ
  exact c.congr fun U => (d U).unique (diff_slope h r e a U φ)

lemma diff_tame (h : Smooth f) (r : Bool) (e : Edge N) (a : Fin 3) :
    Tame (diff r e a f) := continuous_tame (diff_cont h r e a)

lemma diff_const_mul {n : Type*} [Fintype n] [DecidableEq n]
    {O : GaugeField N → Grass n} (h : Smooth O) (r : Bool)
    (e : Edge N) (a : Fin 3) (y : Grass n) (U : GaugeField N) :
    diff r e a (fun U => O U * y) U = diff r e a O U * y :=
  diff_eq (h.map (LinearMap.mulRight ℂ y)) ((diff_slope h r e a U).map (LinearMap.mulRight ℂ y))

end ChargeLimit.Equation
