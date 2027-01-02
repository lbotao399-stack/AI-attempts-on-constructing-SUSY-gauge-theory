import Paper.Separated

/-! # One Gaussian average for a separated product

The order in the list is never changed. The prefix already consists of
physical gluinos. The suffix may still contain auxiliary gluinos. -/

namespace Paper.Axial
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {N : ℕ+} {k : ℕ}

/-- The product in the variables before the average. -/
def shiftedFields (U : GaugeField (N*2)) (x : Fin k → Lattice N) (v : Fin k → Field → ℂ) :=
  (List.ofFn fun j => ∑ m, v j m • shiftedField (x j) U m).prod

lemma absent_suffix (U : GaugeField (N*2)) (x : Fin k → Lattice N) (v : Fin k → Field → ℂ)
    (r : Component N) (e : ∀ j, r.1 ≠ x j) :
    deriv (Sum.inl r) (subst shear (subst first (shiftedFields U x v))) = 0 := by
  induction k with
  | zero => simp [shiftedFields,deriv_one]
  | succ k ih =>
    rw [shiftedFields,List.ofFn_succ,List.prod_cons,map_mul,map_mul]
    refine absent_mul _ ?_ (ih (fun j => x j.succ) (fun j => v j.succ) (fun j => e j.succ))
    simp only [map_sum,map_smul,absent_field U _ (e 0),smul_zero,Finset.sum_const_zero]

theorem disjoint_average (L : Grass (Component N ⊕ Component N) →ₗ[ℂ] ℂ)
    (parts : ∀ Y q, L (Y * gen (Sum.inl q)) =
      ∑ r, onSpin chargeConj q r * L (deriv (Sum.inl r) Y))
    (U : GaugeField (N*2)) (x : Fin k → Lattice N) (h : Function.Injective x)
    (v : Fin k → Field → ℂ) (P : Grassmann N) :
    L (subst second P * subst shear (subst first (shiftedFields U x v))) =
    L (subst second (P * (List.ofFn fun j => ∑ m, v j m • latticeField (x j) U m).prod)) := by
  induction k generalizing P with
  | zero => simp [shiftedFields]
  | succ k ih =>
    let z : Fin k → Lattice N := fun j => x j.succ
    let w : Fin k → Field → ℂ := fun j => v j.succ
    have a (r : Component N) (e : r.1 = x 0) :
        deriv (Sum.inl r) (subst shear (subst first (shiftedFields U z w))) = 0 := by
      exact absent_suffix U z w r fun j t => (Fin.succ_ne_zero j) (h (t.symm.trans e))
    have b := insert_row L parts (fun r _ => absent_second r P) a U (v 0)
    unfold shiftedFields z w at b
    rw [shiftedFields,List.ofFn_succ,List.prod_cons,map_mul (subst (first (n:=Component N))),
      map_mul (subst (shear (N:=N))),← mul_assoc,b,← map_mul (subst (second (n:=Component N))),
      List.ofFn_succ,List.prod_cons,
      ← mul_assoc P]
    exact ih z (h.comp (Fin.succ_injective _)) w _

set_option maxHeartbeats 800000 in
/-- The constant is independent of the insertion, the links and the cut.
In particular the right side need not be expressed by an inverse matrix. -/
theorem fiber_disjoint :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (cut : Lattice N) (U : GaugeField N) (V : GaugeField (N*2))
      (k : ℕ) (x : Fin k → Lattice N), Function.Injective x → ∀ v : Fin k → Field → ℂ,
      fiber cut U (shiftedFields V x v) =
        c * berezin (gaussian (onSpin chargeConj * overlap cut U) *
          (List.ofFn fun j => ∑ m, v j m • latticeField (x j) V m).prod) := by
  refine ⟨_,gaussian_ne (field_unit (N:=N)) charge_transpose,fun cut U V k x h v => ?_⟩
  let B := onSpin chargeConj * overlap cut U
  let M := fromBlocks (-onSpin (N:=N) chargeConj) 0 0 B
  let L := berezinOn ∘ₗ LinearMap.mulLeft ℂ (gaussianOn M)
  have d := disjoint_average L (gaussian_parts (B:=B) charge_transpose field_square) V x h v 1
  rw [map_one,one_mul,one_mul] at d
  have e := berezin_change (shear_kernel cut U) shear_det (subst first (shiftedFields V x v))
  rw [fiber_apply,← e]
  let W := (List.ofFn fun j => ∑ m, v j m • latticeField (x j) V m).prod
  exact d.trans (second_integral (-onSpin (N:=N) chargeConj) B W)

end
end Paper.Axial
