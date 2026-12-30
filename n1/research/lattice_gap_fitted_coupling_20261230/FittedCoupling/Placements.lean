import FittedCoupling.Readings

/-!
# A realization on the same regular array

H reads the short affine Hessian, G reads the normalized gauge test.
L is the short placement of the unit action, S its long placement.
All equalities here are on identity germs. Accounting for differences
of physical masks away from the identity is a separate reset input.
-/

noncomputable section

open Set

namespace FittedCoupling

variable {A V : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [Star A]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [StarAddMonoid V] {D : Set A}

/-- Project a single fixed label array through a real, complex-linear test. -/
def project (E : Labels A V D) (f : V →L[ℂ] ℂ) (hf : ∀ v, f (star v) = star (f v)) :
    Labels A ℂ D where
  Index := E.Index
  term i x := f (E.term i x)
  perm := E.perm
  cap := ‖f‖ * E.cap
  budget x hx := by
    have b := E.budget x hx
    constructor
    · intro s
      rw [← map_sum]
      exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left (b.subtotal s) (norm_nonneg _))
    · obtain ⟨B, upper⟩ := b.total
      refine ⟨‖f‖ * B, fun s => ?_⟩
      calc
        _ ≤ ∑ i ∈ s, ‖f‖ * ‖E.term i x‖ := Finset.sum_le_sum (fun _ _ => f.le_opNorm _)
        _ ≤ ‖f‖ * B := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (upper s) (norm_nonneg _)
  reflect x hx i := by rw [E.reflect x hx i, hf]
  test i _ ho _ hd hm := f.differentiable.comp_differentiableOn (E.test i ho hd hm)

theorem project_value [CompleteSpace V] (E : Labels A V D) (f : V →L[ℂ] ℂ)
    (hf : ∀ v, f (star v) = star (f v)) {x : A} (hx : x ∈ D) :
    (project E f hf).value x = f (E.value x) :=
  (f.map_tsum (label_summable (E.budget x hx))).symm

/-- Data of the unit placements. The zero short read on the long
placement prevents the second subtraction from undoing the first. -/
structure Placements (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [StarAddMonoid V] where
  H : V →L[ℂ] ℂ
  G : V →L[ℂ] ℂ
  L : V
  S : V
  realH : ∀ v, H (star v) = star (H v)
  realG : ∀ v, G (star v) = star (G v)
  realL : star L = L
  realS : star S = S
  unit : H L = 1
  long : H S = 0
  κ : ℝ
  test : G S = (κ : ℂ)
  floor : ℝ
  pos : 0 < floor
  lower : floor ≤ κ

variable (p : Placements V)

def Placements.remove : V →L[ℂ] V :=
  ContinuousLinearMap.id ℂ V - p.H.smulRight p.L

theorem remove_eq (v : V) : p.remove v = v - p.H v • p.L := rfl

def Placements.post : V →L[ℂ] ℂ := p.G.comp p.remove

theorem remove_short (v : V) : p.H (p.remove v) = 0 := by
  rw [remove_eq, map_sub, map_smul, p.unit, smul_eq_mul, mul_one, sub_self]

section

variable [StarModule ℂ V]

theorem remove_real (v : V) : p.remove (star v) = star (p.remove v) := by
  rw [remove_eq, remove_eq, p.realH, star_sub, star_smul, p.realL]

theorem post_real (v : V) : p.post (star v) = star (p.post v) := by
  change p.G (p.remove (star v)) = star (p.G (p.remove v))
  rw [remove_real, p.realG]

/-- Both readings of E. The gauge test on a label i is taken only
after the short term on that same label has been subtracted. -/
def paired (E : Labels A V D) : Readings A D where
  short := project E p.H p.realH
  gauge := project E p.post (post_real p)
  κ := p.κ
  floor := p.floor
  pos := p.pos
  lower := p.lower

theorem paired_price (E : Labels A V D) : (paired p E).price =
    ‖p.H‖ * E.cap + (‖p.post‖ * E.cap) / p.floor := rfl

variable [CompleteSpace V] (E : Labels A V D)

theorem paired_delta {x : A} (hx : x ∈ D) :
    (paired p E).delta x = p.H (E.value x) -
      (-p.G (p.remove (E.value x)) / (p.κ : ℂ)) := by
  simp only [Readings.delta, Readings.second, paired, project_value E _ _ hx]
  rfl

/-- The two zero readings and the signed correction use the same
summed array. Convergence is proved before applying either linear test. -/
theorem paired_zeros {x : A} (hx : x ∈ D) :
    let out := p.remove (E.value x) + (paired p E).second x • p.S
    p.H out = 0 ∧ p.G out = 0 := by
  intro out
  constructor
  · simp only [out, map_add, remove_short, map_smul, p.long, smul_zero, add_zero]
  · unfold out
    rw [map_add, map_smul, smul_eq_mul, p.test]
    have h := gauge_cancel (paired p E) x
    rw [show (paired p E).gauge.value x = p.G (p.remove (E.value x)) from
      project_value E p.post (post_real p) hx] at h
    exact h

end

end FittedCoupling

#print axioms FittedCoupling.project_value
#print axioms FittedCoupling.remove_eq
#print axioms FittedCoupling.remove_short
#print axioms FittedCoupling.remove_real
#print axioms FittedCoupling.post_real
#print axioms FittedCoupling.paired_price
#print axioms FittedCoupling.paired_delta
#print axioms FittedCoupling.paired_zeros
