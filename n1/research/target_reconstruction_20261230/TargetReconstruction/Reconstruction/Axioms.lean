import TargetReconstruction.Reconstruction.Nodes
import TargetReconstruction.Reconstruction.AxiomsWords

/-! The Euclidean clauses in the coordinates of the donor library. -/

namespace TargetReconstruction.Donor
open MeasureTheory Complex Matrix GoT LatticeDag.FieldNodes
open scoped ContDiff SchwartzMap ComplexConjugate
noncomputable section

/-- The two Euclidean matrices differ by a common minus sign. -/
theorem quaternion_point (x : E4) : quaternion (point x) = -euc x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quaternion, point, euc, tm, Fin.sum_univ_four, Fin.sum_univ_three,
      GoT.pauli, Paper.pauli] <;> ring_nf <;> rw [Complex.I_sq] <;> ring

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {o : TargetReconstruction.Ops V} {G : TargetReconstruction.Points V}

/-- Null labels coincide since the change of coordinates is bijective. -/
theorem mem_old_null (v : V) : v ∈ null (oldPoints G) ↔ IsNull G v := by
  constructor
  · intro h k i w y hy
    have eq : (fun j => point (pointEquiv.symm (y j))) = y :=
      funext fun j => pointEquiv.apply_symm_apply (y j)
    have hv := h k i w (fun j => pointEquiv.symm (y j)) (pointEquiv.symm.injective.comp hy)
    rwa [oldPoints, eq] at hv
  · exact fun h k i w _ hx => h k i w _ (point_injective.comp hx)

/-- The empty integral has mass one, and the smooth kernel has the prescribed statistics. -/
theorem old_pointClauses (h : Euclidean o G) :
    PointClauses (oldValue G) (oldPoints G) (oldOps o) where
  empty v f := by
    simp [oldValue, oldPoints, h.empty, volume_pi, Measure.real]
  smooth k v := by
    have smooth : ContDiff ℝ ∞ (fun x : Fin k → E4 => fun j => point (x j)) :=
      contDiff_pi.mpr fun j =>
        pointEquiv.toContinuousLinearEquiv.contDiff.comp (contDiff_apply ℝ E4 j)
    exact (h.smooth k v).comp smooth.contDiffOn fun _ hx => point_injective.comp hx
  kernel _ _ _ _ := rfl
  even k i j hij v x hx hv := h.even k i j hij v _ (point_injective.comp hx) hv
  odd k i j hij v x hx hv hw := h.odd k i j hij v _ (point_injective.comp hx) hv hw

/-- A common donor translation becomes a common translation by its image. -/
theorem old_translation (h : Euclidean o G) : TranslationClause (oldPoints G) := by
  intro k a x v hx
  have add (b : E4) : point (b + a) = point b + point a := pointEquiv.map_add b a
  simp only [oldPoints, add]
  exact h.translation k (point a) _ v (point_injective.comp hx)

/-- The overall sign cancels in rotations and the same labels vanish. -/
theorem old_rotation (h : Euclidean o G) : RotationClauses (oldPoints G) (oldOps o) where
  covariant k A B hA hB x y hx hxy v := by
    refine h.rotation k A B hA hB (fun j => point (x j)) (fun j => point (y j))
      (point_injective.comp hx) (fun j => ?_) v
    rw [quaternion_point, quaternion_point, hxy, mul_neg, neg_mul]
  null_rot g v hv := (mem_old_null _).mpr (h.null_rot g v ((mem_old_null v).mp hv))
  star_rot A B A' B' hA hB v := (mem_old_null _).mpr (h.star_rot A B A' B' hA hB v)

/-- Reflection, positivity and the large-time bound transfer along the word dictionary. -/
theorem old_reflection (h : Euclidean o G) :
    ReflectionClauses (oldValue G) (oldPoints G) (oldOps o) where
  positive n c w w' hw hr := by
    rw [← pointWord_form]
    exact h.positive n c _ _ (fun i => (pointWord_positive _).mpr (hw i))
      (fun i => (pointWord_reflected o _ _).mpr (hr i))
  real w w' hw hr := by
    rw [← pointWord_value, ← pointWord_value]
    exact h.real _ _ ((pointWord_ordered _).mpr hw) ((pointWord_reflected o _ _).mpr hr)
  bounded w w' wt hw hr ht := by
    obtain ⟨C, hC⟩ := h.bounded (pointWord w) (pointWord w') (fun t => pointWord (wt t))
      ((pointWord_positive _).mpr hw) ((pointWord_reflected o _ _).mpr hr)
      (fun t ht' => (pointWord_moved _ _ _).mpr (ht t ht'))
    refine ⟨C, fun t ht' => ?_⟩
    rw [← pointWord_value, pointWord_append]
    exact hC t ht'
  null_star v hv := (mem_old_null _).mpr (h.null_star v ((mem_old_null v).mp hv))
  star_star v := (mem_old_null _).mpr (h.star_star v)

/-- The time slab and the Schwartz seminorms give the same operator bound. -/
theorem old_operatorBound (h : Euclidean o G) : OperatorBound (oldValue G) (oldOps o) := by
  intro v
  obtain ⟨N, C, s, bound⟩ := h.bound v
  refine ⟨N, C, s, ?_⟩
  intro ε hε hε' f hf hslab n m c d w w' e u u' e' hw hu
  have slab : ∀ y ∈ tsupport (pointTest f), |y 3| ≤ ε / 2 := by
    rw [pointEquiv.surjective.forall]
    simpa only [pointTest_support, pointEquiv_time, abs_neg] using hslab
  rw [← pointWord_form, ← pointWord_form, ← pointWord_form, ← pointTest_sup]
  refine bound ε hε hε' (pointTest f) ((pointTest_compact f).mpr hf) slab n m c d
    (fun i => pointWord (w i)) (fun i => pointWord (w' i)) (fun i => pointWord (e i))
    (fun j => pointWord (u j)) (fun j => pointWord (u' j)) (fun j => pointWord (e' j)) ?_ ?_
  · intro i
    obtain ⟨hp, hr, l, hm, hl⟩ := hw i
    exact ⟨(pointWord_positive _).mpr hp, (pointWord_reflected o _ _).mpr hr, pointWord l,
      (pointWord_moved _ _ _).mpr hm, (pointWord_reflected o _ _).mpr hl⟩
  · intro j
    obtain ⟨hp, hr, hm⟩ := hu j
    exact ⟨(pointWord_positive _).mpr hp, (pointWord_reflected o _ _).mpr hr,
      (pointWord_moved _ _ _).mpr hm⟩

/-- The Euclidean hypotheses imply all five donor axioms. -/
theorem toAxioms : ToAxioms := by
  intro V _ _ o G h
  exact ⟨old_pointClauses h, old_translation h, old_rotation h, old_reflection h,
    old_operatorBound h⟩

end
end TargetReconstruction.Donor
