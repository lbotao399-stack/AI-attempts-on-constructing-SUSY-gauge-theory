import ChargeLimit.EquationOverlap

/-! A polynomial projector cannot see a link outside its prescribed
ball. Either endpoint suffices, including for the incoming rooted derivative. -/
noncomputable section
open Paper Matrix Filter YM.CF
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tail
attribute [local instance] YM.CF.opCStarAlgebra

open Equation (Edge)
variable {N : ℕ+} {V : GaugeField N} {cut : Lattice N} {e : Edge N} {r : Bool} {a : Fin 3}

open YM.CF.Lat

def near (x : Lattice N) (k : ℕ) (e : Edge N) :=
  distance x e.1 ≤ 1+k*2 ∧ distance x (e.1+unitStep e.2) ≤ 1+k*2

lemma safe (cut : Lattice N) (h : Regular V) : Safe (hermitianWilson cut V) := by
  rw [← hermitian_is]
  exact band adjointHom V cut (plaq_regular V h)

lemma outside (r : Bool) (V : GaugeField N) (e : Edge N) (a : Fin 3)
    (t : ℝ) {x : Lattice N} {k : ℕ} (h : ¬near x k e) :
    YM.Lattice.Agrees (within x (1+k*2)) (Equation.turn r e a t V) V := by
  intro l h₁ h₂
  exact Equation.untouched (e:=e) (show l ≠ e from fun he => h (he ▸ And.intro h₁ h₂)) _ _ _ _

lemma poly_fixed (r : Bool) (cut : Lattice N) (V : GaugeField N) (e : Edge N)
    (a : Fin 3) (t : ℝ) (p q : Component N) {k : ℕ} (h : ¬near p.1 k e) :
    approxP (hermitianWilson cut (Equation.turn r e a t V)) k p q =
      approxP (hermitianWilson cut V) k p q := by
  rw [← hermitian_is,← hermitian_is]
  exact (approximateLocal adjointHom cut k).localU p q _ _ (outside _ _ _ _ _ h)

lemma rooted (r : Bool) (x : Lattice N) (j : Fin 4) (p : Lattice N)
    {k : ℕ} (h : 1+k*2 < distance p x) : ¬near p k (Equation.coarse r x j) := by
  cases r
  · exact fun b => h.not_ge b.1
  intro b
  have he : (Equation.coarse true x j).1 + unitStep (Equation.coarse true x j).2 = x :=
    sub_add_cancel x (unitStep j)
  exact h.not_ge (he ▸ b.2)

end ChargeLimit.Tail
