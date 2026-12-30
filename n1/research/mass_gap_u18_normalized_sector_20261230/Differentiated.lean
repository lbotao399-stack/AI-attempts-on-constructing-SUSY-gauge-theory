import PhysicalSector.Reflection
import LatticeDag.FreeLevel

/-! The lattice experiment will use a differentiated test and an
undifferentiated column. Move the derivative in the continuum limit.
On the reflected half, time reversal acts after differentiation. -/
noncomputable section
open GoT LatticeGap LatticeDag.FieldNodes Function
open scoped ComplexConjugate
namespace PhysicalSector

variable {S : Schwinger} {G : Points} {o : Ops} {f : Fin 2 → Test}

theorem same_reflection (g : Test) : adjoint g = theta g := by
  have e (x : E4) : Zero.refl x = LatticeDag.FieldNodes.flip x := by
    ext i
    rw [Zero.refl_apply]
    by_cases hi : i = 0
    · subst i
      rw [if_pos rfl, flip_zero]
    · simp [hi, LatticeDag.FieldNodes.flip, e0, EuclideanSpace.single_apply, Ne.symm hi]
  ext x
  rw [adjoint, Zero.rf_apply, GoT.cj_apply, theta_apply, e]

theorem pair_reversal {Y : Type} (r : Y → Y) (a b : Y) :
    reflected r ![a, b] = ![r b, r a, a, b] := by
  funext i
  exact Fin.addCases (fun i => by rw [(reflected_at r _ i).1]; fin_cases i <;> rfl)
    (fun i => by rw [(reflected_at r _ i).2]; fin_cases i <;> rfl) i

def differentiated (f : Fin 2 → Test) : Fin 2 → Test :=
  update f 1 (dt 0 (f 1))

theorem differentiated_later (hf : Later f) : Later (differentiated f) := by
  refine ⟨ordered_mono hf.1 1 (dt_supp 0 _), ?_⟩
  intro i x hx
  apply hf.2 i x
  by_cases eq : i = 1
  · subst i
    exact dt_supp 0 (f 1) (by simpa only [differentiated, update_self] using hx)
  · simpa only [differentiated, update_of_ne eq] using hx

theorem pair_by_parts (h : PointClauses S G o) (d : DerivativeClause G o)
    (hf : Later f) (W V : Label) :
    S 2 ![W, V] (differentiated f) = -S 2 ![W, o.der 0 V] f := by
  simpa only [differentiated, up1, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    using S_dt h d ![W, V] hf.1 1 0

theorem four_by_parts (h : PointClauses S G o) (rf : ReflectionClauses S G o)
    (d : DerivativeClause G o) (hf : Later f) (W V : Label) :
    S 4 (reflected o.star ![W, V]) (reflected adjoint (differentiated f)) =
    S 4 (reflected o.star ![W, o.der 0 V]) (reflected adjoint f) := by
  let x := reflected adjoint f
  let B := reflected o.star ![W, V]
  have hx : TimeOrdered x := reflected_ordered hf
  have head : x 0 = theta (f 1) := (congrArg adjoint (show f (0 : Fin 2).rev = f 1 from rfl)).trans
    (same_reflection _)
  have tail : x 3 = f 1 := rfl
  have b : B 0 = o.star V := rfl
  have b' : B 3 = V := rfl
  let y := update x 3 (dt 0 (f 1))
  have hy : TimeOrdered y := ordered_mono hx 3 (by rw [tail]; exact dt_supp _ _)
  have same : update y 0 (theta (f 1)) = y := by
    have a : y 0 = theta (f 1) := by unfold y; rw [update_of_ne (by decide : (0 : Fin 4) ≠ 3), head]
    rw [← a, update_eq_self]
  have first := S_star_ders h rf d B y 0 V (f 1) (same.symm ▸ hy) [0]
  rw [same, ← b, update_eq_self] at first
  have e : update y 0 (theta (dts [0] (f 1))) = reflected adjoint (differentiated f) := by
    funext i
    fin_cases i <;> simp [y, differentiated, x, dts, same_reflection, reflected] <;> rfl
  rw [e] at first
  let A := update B 0 (o.star (o.der 0 V))
  have a : A 3 = V := by simp [A, b']
  have last := S_dt h d A hx 3 0
  rw [a, tail] at last
  have back : update A 3 (o.der 0 V) = reflected o.star ![W, o.der 0 V] := by
    funext i
    fin_cases i <;> simp [A, B, pair_reversal]
  rw [back] at last
  change S 4 B _ = _
  rw [first]
  change (-1 : ℂ) ^ 1 * S 4 A y = _
  rw [show S 4 A y = _ from last, pow_one, neg_one_mul, neg_neg]

#print axioms PhysicalSector.same_reflection
#print axioms PhysicalSector.pair_reversal
#print axioms PhysicalSector.differentiated
#print axioms PhysicalSector.differentiated_later
#print axioms PhysicalSector.pair_by_parts
#print axioms PhysicalSector.four_by_parts
end PhysicalSector
