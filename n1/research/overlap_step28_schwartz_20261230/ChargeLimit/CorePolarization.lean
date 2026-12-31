import ChargeLimit.CoreNull
import ChargeLimit.CoreFaithful

/-! The chiral test needs only diagonal pairings between
single variations at one strictly positive separation.
No products of current limits are involved. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t r : ℝ}
variable {A B T U : D →ₗ[ℂ] D} {x y : D}
open Complex Physical Flux
variable {q : Action D} {χ : Fin 3} {i : Fin 2}

variable {C : Carrier G} {u v w z : C.H}

namespace Gaps

def Ray (G : Entries D) (S : ℝ → Three → D → D) (A B : Module.End ℂ D) :=
  ∃ t, 0 < t ∧ ∀ x, G (B x) (S t 0 (A x)) = 0

def ThreeRays (G : Entries D) (S : ℝ → Three → D → D) (q : Action D) : Prop :=
  (∀ i, Ray G S (q.left i) (q.right i)) ∧
    Ray G S (q.left 0 + q.left 1) (q.right 0 + q.right 1)

lemma ray_iff (w : ShiftLaw G S) (C : Carrier G) (h : Paired G S A B) :
    Ray G S A B ↔ ∀ x, C.eval ((A*A) x) = 0 := by
  constructor
  · rintro ⟨t,ht,he⟩
    apply (w.one_level C ht 0 _).mp
    intro x
    rw [Module.End.mul_apply,h t ht]
    exact he x
  intro he
  refine ⟨1,one_pos,fun x => ?_⟩
  rw [← h 1 one_pos]
  exact (w.one_level C one_pos 0 _).mpr he x

lemma no_chiral_iff (C : Carrier G) :
    NoChiralFlux G q ↔ ∀ i j x, C.eval ((q.left i * q.left j + q.left j * q.left i) x) = 0 := by
  constructor
  · intro h i j x
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [← C.square,h i j x,zero_re]
  intro h i j x
  dsimp only
  rw [← C.form,h,inner_zero_left]

theorem three_rays_iff (b : Calculus G S q χ) (p : MatesOn G S q ⊤) :
    ThreeRays G S q ↔ NoChiralFlux G q := by
  let C := b.gram.carrier
  rw [no_chiral_iff C]
  unfold ThreeRays
  simp_rw [ray_iff b.shifts C ((p.left 0).add b.shifts (p.left 1)),
    fun i => ray_iff b.shifts C (p.left i)]
  constructor
  · rintro ⟨hd,hs⟩ i j x
    have he := hs x
    rw [mul_add,add_mul,add_mul] at he
    simp only [LinearMap.add_apply,map_add,hd,zero_add,add_zero] at he
    fin_cases i <;> fin_cases j <;>
      simp only [LinearMap.add_apply,map_add,hd,add_zero] <;>
      first | exact he | exact (add_comm _ _).trans he
  intro h
  have hd (i : Fin 2) (x : D) : C.eval ((q.left i * q.left i) x) = 0 := by
    have he := h i i x
    rw [LinearMap.add_apply,map_add,← two_smul ℂ,smul_eq_zero] at he
    exact he.resolve_left (by norm_num)
  refine ⟨hd,fun x => ?_⟩
  rw [mul_add,add_mul,add_mul]
  simpa only [LinearMap.add_apply,map_add,hd,zero_add,add_zero] using h 1 0 x

end Gaps
end ChargeLimit.Heat
