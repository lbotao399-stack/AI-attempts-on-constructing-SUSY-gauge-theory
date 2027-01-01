import TargetChargedProduct.Tail

/-! A tail close to one gives a nonsingular limit, without commutation. -/

namespace TargetReconstruction.ShortTest.Charged
open MeasureTheory Filter Paper
open scoped Topology ComplexConjugate
noncomputable section

/-- A compact neighborhood of the identity inside the invertible matrices. -/
theorem compact_units : ∃ K : Set Plane, IsCompact K ∧ K ∈ 𝓝 (1 : Plane) ∧
    ∀ X ∈ K, X.det ≠ 0 := by
  letI : LocallyCompactSpace Plane := inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℂ))
  have op : IsOpen {X : Plane | X.det ≠ 0} :=
    isOpen_ne_fun continuous_id.matrix_det continuous_const
  obtain ⟨K,hK,hi,h⟩ := exists_compact_subset op (show (1 : Plane).det ≠ 0 by simp)
  exact ⟨K,hK,mem_interior_iff_mem_nhds.mp hi,fun _ e => h e⟩

theorem product_limit {P : ℕ → Plane} {T : Interval → Plane}
    (regular : ∀ i, (P i).det ≠ 0)
    (glue : ∀ u : Interval, P u.last = P u.first * T u)
    (near : Tendsto T late (𝓝 1)) :
    ∃ D : Plane, D.det ≠ 0 ∧ Tendsto P atTop (𝓝 D) := by
  obtain ⟨K,hK,hi,h⟩ := compact_units
  obtain ⟨i,he⟩ := (uniform.mp (near.eventually (show ∀ᶠ x in 𝓝 (1 : Plane), x ∈ K from hi))).exists
  letI : FirstCountableTopology Plane :=
    inferInstanceAs (FirstCountableTopology (Fin 2 → Fin 2 → ℂ))
  have hC := hK.image (continuous_const.mul continuous_id : Continuous (fun x => P i * x))
  have hP : ∀ᶠ q in atTop, P q ∈ (fun x => P i * x) '' K := by
    filter_upwards [eventually_ge_atTop i] with q hq
    exact ⟨_, he q hq, (glue ⟨i,q,hq⟩).symm⟩
  obtain ⟨D,⟨a,ha,hD⟩,u,hu,tu⟩ := hC.tendsto_subseq' hP.frequently
  refine ⟨D, ?_, ?_⟩
  · change P i * a = D at hD
    rw [← hD,Matrix.det_mul]
    exact mul_ne_zero (regular i) (h _ ha)
  have tv := near.comp (later hu)
  have tt := tu.mul (inverse_limit tv)
  rw [mul_one] at tt
  refine tt.congr' ?_
  filter_upwards [tv.eventually (show ∀ᶠ x in 𝓝 (1 : Plane), x ∈ K from hi)] with n hn
  let v : Interval := ⟨n,u n,hu.id_le n⟩
  change P v.last * (T v)⁻¹ = P v.first
  have e : IsUnit (T v).det := isUnit_iff_ne_zero.mpr (h _ hn)
  rw [glue v,mul_assoc,Matrix.mul_nonsing_inv (T v) e,mul_one]

end
end TargetReconstruction.ShortTest.Charged
