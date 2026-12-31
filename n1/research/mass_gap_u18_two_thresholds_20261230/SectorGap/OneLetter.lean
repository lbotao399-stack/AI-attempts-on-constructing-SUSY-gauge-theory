import SectorGap.Stieltjes

/-!
# From one repeated positive denominator to two commuting ones

The order in the product matters: first approximate a power of the
second denominator, then the original vector. No growth assumption
on mixed powers, or on a pair of fields, is required.
-/

noncomputable section
open scoped InnerProductSpace
namespace SectorGap.Defect

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {E : Submodule ℂ H} {S : Submodule ℂ E}
  {A B : Module.End ℂ E}

structure Single (S : Submodule ℂ E) (A : Module.End ℂ E) : Prop where
  symm : ∀ y z, ⟪A y,z⟫_ℂ = ⟪y,A z⟫_ℂ
  pos : ∀ y, ‖y‖^2 ≤ (⟪y,A y⟫_ℂ).re
  preserve : ∀ y ∈ S, A y ∈ S
  growth : ∀ y ∈ S, Growth A y

theorem Single.powers (h : Single S A) {x : E} (hx : x ∈ S) (n : ℕ) :
    (A^n) x ∈ S := by
  induction n with
  | zero => simpa using hx
  | succ n ih => rw [pow_succ',Module.End.mul_apply]; exact h.preserve _ ih

theorem product_zero (a : Single S A) (b : Single S B) (ab : Commute A B)
    (f : E →L[ℂ] ℂ) (zero : ∀ z : E, f ((A*B) z) = 0) (x : E) (hx : x ∈ S) : f x = 0 := by
  apply cyclic b.symm b.pos (b.growth x hx)
  intro n
  apply cyclic a.symm a.pos (a.growth _ (b.powers hx _))
  intro m
  rw [← Module.End.mul_apply,pow_succ' A,pow_succ' B,← mul_assoc,
    mul_assoc A,(ab.pow_left m).eq,← mul_assoc,mul_assoc (A*B),Module.End.mul_apply]
  exact zero _

/-- Density in the full Hilbert space, with an incomplete initial
domain and a still smaller space of trial vectors. -/
theorem product_dense (a : Single S A) (b : Single S B) (ab : Commute A B)
    (total : Dense (Set.range (fun x : S => ((x:E):H)))) :
    DenseRange (fun z : E => ((A*B) z : H)) := by
  let R : E →ₗ[ℂ] H := E.subtype.comp (A*B)
  change Dense (LinearMap.range R : Set H)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff]
  apply eq_bot_iff.mpr
  intro v hv
  rw [Submodule.mem_bot]
  have h := ((LinearMap.range R).mem_orthogonal' v).mp hv
  let f : E →L[ℂ] ℂ := (innerSL ℂ v).comp E.subtypeL
  have z : ∀ w : E, f ((A*B) w) = 0 := fun w => h _ ⟨w,rfl⟩
  have p : ∀ y ∈ Set.range (fun x : S => ((x:E):H)), ⟪v,y⟫_ℂ = 0 := by
    rintro _ ⟨x,rfl⟩
    exact product_zero a b ab f z x x.property
  have all := isClosed_eq (innerSL ℂ v).continuous (continuous_const (y := (0:ℂ)))
  have vv : ⟪v,v⟫_ℂ = 0 := closure_minimal (s := Set.range (fun x : S => ((x:E):H)))
    (t := {y : H | innerSL ℂ v y = 0}) (fun y hy => p y hy) all (total v)
  exact inner_self_eq_zero.mp vv

end SectorGap.Defect
#print axioms SectorGap.Defect.product_zero
#print axioms SectorGap.Defect.product_dense
