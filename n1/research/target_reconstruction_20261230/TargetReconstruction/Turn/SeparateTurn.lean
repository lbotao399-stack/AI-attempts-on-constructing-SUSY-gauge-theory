import TargetReconstruction.Turn.Nodes
import TargetReconstruction.Periodic.PointGeometry

/-! # Separation of supports under coordinate turns -/

namespace TargetReconstruction
open Matrix Complex Paper
noncomputable section

private lemma turnGroup_mem {α : Type} {R : α → α → Prop} {l l' : List α}
    (h : List.Forall₂ R l l') {b : α} (hb : b ∈ l') : ∃ a ∈ l, R a b := by
  induction h with
  | nil => simp at hb
  | @cons x y u v h _ ih =>
    rcases List.mem_cons.mp hb with rfl | h'
    · exact ⟨x, List.mem_cons_self, h⟩
    · obtain ⟨a, ha, e⟩ := ih h'
      exact ⟨a, List.mem_cons_of_mem _ ha, e⟩

private def turnGroup_vec (n : Fin 4 → ℤ) : Space := WithLp.toLp 2 fun k => (n k : ℝ)

private lemma turnGroup_period {i j : Fin 4} (ne : i ≠ j) (n : Fin 4 → ℤ) :
    ∃ m, quarterPoint i j (turnGroup_vec m) = turnGroup_vec n := by
  refine ⟨fun k => if k = i then n j else if k = j then -n i else n k, ?_⟩
  ext k
  by_cases h : k = j
  · subst k; simp [turnGroup_vec, quarterPoint]
  by_cases g : k = i
  · subst k; simp [turnGroup_vec, quarterPoint, ne, ne.symm]
  simp [turnGroup_vec, quarterPoint, h, g]

private lemma turnGroup_apart {V : Type} {d ε : ℝ} {w w' : Word V} (L : Space ≃ₗᵢ[ℝ] Space)
    (hn : ∀ n, ∃ m, L (turnGroup_vec m) = turnGroup_vec n)
    (h : List.Forall₂ (fun e e' => tsupport e'.2 = L '' tsupport e.2) w w') (a : Apart d ε w) :
    Apart d ε w' := by
  refine ⟨?_, ?_⟩
  · intro b hb
    obtain ⟨x, hx, eq⟩ := turnGroup_mem h hb
    rw [HasCompactSupport, eq]
    exact (a.1 x hx).image L.continuous
  have p := a.2
  clear a
  induction h with
  | nil => exact .nil
  | @cons x x' u u' e h ih =>
    rw [List.pairwise_cons] at p ⊢
    refine ⟨?_, ih p.2⟩
    intro y' hy' s hs t ht n
    obtain ⟨y, hy, e'⟩ := turnGroup_mem h hy'
    rw [e] at hs
    rw [e'] at ht
    obtain ⟨r, hr, rfl⟩ := hs
    obtain ⟨q, hq, rfl⟩ := ht
    obtain ⟨m, hm⟩ := hn n
    change ε ≤ ‖L r - L q - d • turnGroup_vec n‖
    rw [← hm, ← map_smul, ← map_sub, ← map_sub, L.norm_map]
    exact p.1 y hy r hr q hq m

theorem quarterSeparate_of (hp : QuarterPoints) : QuarterSeparate := by
  rintro V _ _ o d i j ne A B q w w' ⟨ε, hε, a⟩ h
  let T : Space →ₗ[ℝ] Space :=
    { toFun := quarterPoint i j
      map_add' := by
        intro x y; ext k; simp only [quarterPoint, PiLp.add_apply]; split_ifs <;> ring
      map_smul' := by
        intro r x; ext k; simp only [quarterPoint, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  have hn (x) : ‖T x‖ = ‖x‖ := by
    have he : quaternion (T x) = A.val * quaternion x * B.valᵀ := hp i j ne A B q x
    have e := congrArg Matrix.det he
    rw [Periodic.Point.quat_det, det_mul, det_mul, det_transpose, A.property, B.property,
      one_mul, mul_one, Periodic.Point.quat_det, ← ofReal_pow, ← ofReal_pow, ofReal_inj] at e
    nlinarith [norm_nonneg (T x), norm_nonneg x]
  let U : Space →ₗᵢ[ℝ] Space := ⟨T, hn⟩
  let L := U.toLinearIsometryEquiv rfl
  refine ⟨ε, hε, turnGroup_apart L (turnGroup_period ne) ?_ a⟩
  apply List.Forall₂.imp _ h
  intro e e' he
  have eq : ⇑e.2 = e'.2 ∘ L.toHomeomorph := funext fun x => (he.2 x _ (hp i j ne A B q x)).symm
  rw [eq, tsupport_comp_eq_preimage]
  exact (Set.image_preimage_eq _ L.surjective).symm

end
end TargetReconstruction
