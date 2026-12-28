import LocalBounds.TimeEndpoint

/-!
# The translation generators and dotted charge on the smooth domain

The two insertions required in a point-form identity commute with the
same translations and the same positive energy windows. Adjointing
here only uses the canonical common-domain adjoint in Ops D.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose
open Continuum
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    (g : Generators m) (pos : ∀ x : D, 0 ≤ (⟪x,s.energy x⟫_ℂ).re)
    (A : Point s) (f : TimeTest) (n : ℕ)
local notation "OpH" => H →L[ℂ] H

def Compose.coreWindow (s : Sector D) (he : 0 ≤ e) : Ops D :=
  let P := (s.cut.core he).comp D.subtype
  ⟨P,P,fun u v => s.cut.hermitian e he u v⟩

def Compose.invariantOperator (m : Motion s) (B : Ops D) : Prop :=
  (∀ x, Commute (m.implementer x) B) ∧
  (∀ e (he : 0 < e), Commute (coreWindow s he.le) B)

theorem Compose.invariant_dagger {B : Ops D} (h : invariantOperator m B) :
    invariantOperator m B.dagger := by
  have adj {R : Ops D} (hR : Commute R B) : Commute R.dagger B.dagger := by
    have h := congrArg (fun C : Ops D => C.dagger) hR.symm.eq
    dsimp only at h
    rw [Ops.reverse,Ops.reverse] at h
    exact h
  constructor
  · intro x
    have eq : (m.implementer (-x)).dagger = m.implementer x := by
      apply Subtype.ext
      apply (m.implementer (-x)).pair.unique
      intro u v
      change ⟪m.U (-x) u,(v:H)⟫_ℂ = ⟪(u:H),m.U x v⟫_ℂ
      rw [← m.unitary x,ContinuousLinearMap.adjoint_inner_left]
    exact eq ▸ adj (h.1 (-x))
  · intro e he
    have eq : (coreWindow s he.le).dagger = coreWindow s he.le :=
      (Ops.self_iff _).mpr fun u v => s.cut.hermitian e he.le u v
    exact eq ▸ adj (h.2 e he)

theorem Compose.invariant_sum {ι : Type*} [Fintype ι] (B : ι → Ops D) (c : ι → ℂ)
    (h : ∀ i, invariantOperator m (B i)) : invariantOperator m (∑ i, c i • B i) := by
  have comm (A : Ops D) (e : ∀ i, Commute A (B i)) : Commute A (∑ i, c i • B i) := by
    change A * _ = _ * A
    rw [Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => ((e i).smul_right (c i)).eq
  exact ⟨fun x => comm _ fun i => (h i).1 x,fun e he => comm _ fun i => (h i).2 e he⟩

theorem Compose.generator_motion (i : Fin 4) (x : Spacetime) (v : D) :
    (g.π i).act (m.move x v) = m.move x ((g.π i).act v) := by
  have a := (full_derivative g (m.move x v) 0).hasLineDerivAt (Hook.e i)
  have b := (full_derivative g v x).hasLineDerivAt (Hook.e i)
  have axis (u : D) : tangent (velocity g u) (Hook.e i) = velocity g u i := by
    rw [tangent_apply]
    simp [Hook.e,Pi.single_apply,ite_smul]
  unfold HasLineDerivAt at a b
  have eq : (fun t : ℝ => m.U (0 + t • Hook.e i) (m.move x v)) =
      (fun t : ℝ => m.U (x + t • Hook.e i) v) := by
    funext t
    change (m.U (0 + t • Hook.e i) * m.U x) v = _
    rw [zero_add,← m.add,add_comm]
  rw [eq] at a
  have h := a.unique b
  change m.U 0 (tangent (velocity g (m.move x v)) (Hook.e i)) =
    m.U x (tangent (velocity g v) (Hook.e i)) at h
  rw [m.zero,ContinuousLinearMap.one_apply,axis,axis,velocity,velocity,map_smul] at h
  exact Subtype.ext (smul_right_injective _ (neg_ne_zero.mpr Complex.I_ne_zero) h)

theorem Compose.invariant_generator (w : Spacetime) : invariantOperator m (generatorField g w) := by
  apply invariant_sum
  intro i
  constructor
  · intro x
    apply Subtype.ext
    exact LinearMap.ext fun v => (generator_motion g i x v).symm
  · intro e he
    apply Subtype.ext
    exact LinearMap.ext fun v => Subtype.ext (g.reduce e he i v)

theorem Compose.invariant_dotted {φ : Grading s} (q : Charges g φ) (z : UniformGradient.Z) :
    invariantOperator m (dottedField q z) := by
  apply invariant_sum
  intro i
  constructor
  · intro x
    apply Subtype.ext
    exact LinearMap.ext fun v => (g.intertwines _ (fun j => q.bar_comm j i) x v).symm
  · intro e he
    apply Subtype.ext
    exact LinearMap.ext fun v => Subtype.ext (bar_reduce q he.le i v)

#print axioms XuGap.Compose.invariant_dagger
#print axioms XuGap.Compose.invariant_sum
#print axioms XuGap.Compose.generator_motion
#print axioms XuGap.Compose.invariant_generator
#print axioms XuGap.Compose.invariant_dotted
end XuGap
