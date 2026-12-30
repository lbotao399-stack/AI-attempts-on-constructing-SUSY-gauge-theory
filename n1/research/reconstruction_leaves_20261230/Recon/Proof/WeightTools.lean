import Recon.Stmt.FreeStep
import WardLib.SpinBlocks
import WardProof.UnitaryDense

/-!
# Weights of the two tori

* `coeffs`: a finite combination of the characters `z ↦ z ^ k` that is one at `k = l` and zero at the other weights of a finite set.
* `projector`: the same combination of torus elements maps a space of finite dimension to the vectors of weight `l`.
* `Q`: the two projectors together, for labels.
-/

noncomputable section

open Filter Complex Matrix GoT.Theory GoT.WardLib LatticeGap LatticeDag.Ring LatticeDag.RingSplit Function

namespace Recon.Free

/-- The value of a character. -/
abbrev ch (k : ℤ) (z : ℂˣ) : ℂ := ((z ^ k : ℂˣ) : ℂ)

theorem coeffs (s : Finset ℤ) (l : ℤ) : ∃ (S : Finset ℂˣ) (a : ℂˣ → ℂ), ∀ k ∈ s, ∑ z ∈ S, a z * ch k z = if k = l then 1 else 0 := by
  classical
  let e : ℂˣ → (s → ℂ) := fun z k => ch k z
  have top : Submodule.span ℂ (Set.range e) = ⊤ := by
    by_contra hn
    obtain ⟨f, f0, hf⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hn) inferInstance
    refine f0 (LinearMap.pi_ext' fun k => LinearMap.ext_ring ?_)
    have := Sl2.zpow_zero (s := s) (Y := fun k => if h : k ∈ s then f (Pi.single ⟨k, h⟩ 1) else 0) (fun z => ?_) k k.2
    · simpa using this
    · have a : f (e z) = 0 := (Submodule.mem_bot ℂ).1 (hf ▸ Submodule.mem_map_of_mem (Submodule.subset_span ⟨z, rfl⟩))
      refine Eq.trans ?_ a
      rw [pi_eq_sum_univ (e z), map_sum, ← Finset.sum_coe_sort s]
      refine Finset.sum_congr rfl fun k _ => ?_
      beta_reduce
      rw [map_smul, dif_pos k.2]
      congr 2; funext j; simp [Pi.single_apply, eq_comm]
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp (v := e)).1
    (top ▸ Submodule.mem_top (x := fun k : s => if (k : ℤ) = l then (1 : ℂ) else 0))
  refine ⟨c.support, c, fun k hk => ?_⟩
  have := congrFun hc ⟨k, hk⟩
  rw [Finsupp.sum, Finset.sum_apply] at this
  simpa [e] using this

section
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {σ : SL →* Module.End ℂ V}

/-- **Projection to a weight** by a finite combination of torus elements. -/
theorem projector (P : Sl2.Poly σ) (D : Submodule ℂ V) [FiniteDimensional ℂ D] (hD : ∀ A, ∀ v ∈ D, σ A v ∈ D) (l : ℤ) :
    ∃ (S : Finset ℂˣ) (a : ℂˣ → ℂ), ∑ z ∈ S, a z * ch l z = 1 ∧ ∀ v ∈ D, Sl2.Wt σ l (∑ z ∈ S, a z • σ (Sl2.dg z) v) := by
  classical
  have fin := Sl2.finite_weights (σ := σ) D
  obtain ⟨S, a, h⟩ := coeffs (insert l fin.toFinset) l
  refine ⟨S, a, by simpa using h l (Finset.mem_insert_self _ _), fun v hv => ?_⟩
  obtain ⟨s, X, hX, e⟩ := Sl2.laurent P hD hv 1 1
  simp only [one_mul, mul_one] at e
  have wt : ∀ k ∈ s, Sl2.Wt σ k (X k) := fun k hk y => by
    rw [← sub_eq_zero]
    refine Sl2.zpow_zero (s := s) (Y := fun k => σ (Sl2.dg y) (X k) - ((y ^ k : ℂˣ) : ℂ) • X k) (fun z => ?_) k hk
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    have a := e (y * z)
    rw [Sl2.dg_mul, map_mul, Module.End.mul_apply, e z, map_sum] at a
    simp only [map_smul] at a
    rw [a]
    exact Finset.sum_congr rfl fun k _ => by rw [smul_smul, mul_zpow, Units.val_mul, mul_comm]
  have E : ∑ z ∈ S, a z • σ (Sl2.dg z) v = ∑ k ∈ s, (∑ z ∈ S, a z * ch k z) • X k := by
    simp only [e, Finset.smul_sum, Finset.sum_smul, smul_smul]
    exact Finset.sum_comm
  intro y
  rw [E, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [map_smul, wt k hk y]
  by_cases x : X k = 0
  · simp [x]
  rw [h k (Finset.mem_insert_of_mem (fin.mem_toFinset.2 ⟨_, hX k, x, wt k hk⟩))]
  split_ifs with c
  · rw [c, smul_comm]
  · simp

end

variable {T : GoT.Theory}

/-- The right rotations. -/
def right (T : GoT.Theory) : SL →* Module.End ℂ T.L := T.rot.comp (MonoidHom.inr SL SL)

theorem right_apply (A : SL) (V : T.L) : right T A V = T.rot (1, A) V := rfl

theorem right_poly (ro : LabelRotations T) : Sl2.Poly (right T) :=
  Reducible.pol_right (ρ := T.rot) fun V ℓ => by obtain ⟨p, hp⟩ := ro.rot_poly V ℓ; exact ⟨p, fun g => hp g.1 g.2⟩

theorem rot_mul (g g' : SL × SL) (V : T.L) : T.rot g (T.rot g' V) = T.rot (g * g') V := by rw [map_mul]; rfl

theorem tw_iff {l r : ℤ} {V : T.L} (a : Sl2.Wt (left T) l V) (b : Sl2.Wt (right T) r V) : TW T l r V := fun w z => by
  have := b z
  rw [right_apply] at this
  rw [show (Sl2.dg w, Sl2.dg z) = (Sl2.dg w, 1) * ((1 : SL), Sl2.dg z) by simp, ← rot_mul, this, map_smul, ← left_apply, a w, smul_smul, mul_comm]

/-- **Projection of labels to a weight `(l, r)`** by a finite combination of torus elements. -/
theorem project (sp : LabelSpaces T) (ro : LabelRotations T) (n : ℕ) (l r : ℤ) : ∃ (S S' : Finset ℂˣ) (a a' : ℂˣ → ℂ),
    ∑ w ∈ S, ∑ z ∈ S', (a w * a' z) * (ch l w * ch r z) = 1 ∧
    ∀ V ∈ T.dim n, TW T l r (∑ w ∈ S, ∑ z ∈ S', (a w * a' z) • T.rot (Sl2.dg w, Sl2.dg z) V) := by
  haveI := sp.dim_finite n
  obtain ⟨S, a, h, k⟩ := projector (left_poly ro) (T.dim n) (fun A v hv => ro.rot_dim _ _ _ hv) l
  obtain ⟨S', a', h', k'⟩ := projector (right_poly ro) (T.dim n) (fun A v hv => ro.rot_dim _ _ _ hv) r
  refine ⟨S, S', a, a', ?_, fun V hV => tw_iff ?_ ?_⟩
  · rw [← one_mul (1 : ℂ)]; nth_rw 1 [← h]; rw [← h', Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · convert k (∑ z ∈ S', a' z • right T (Sl2.dg z) V) (Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ (ro.rot_dim _ _ _ hV)) using 1
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_smul, smul_smul, left_apply, right_apply, rot_mul]; simp
  · convert k' (∑ w ∈ S, a w • left T (Sl2.dg w) V) (Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ (ro.rot_dim _ _ _ hV)) using 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_smul, smul_smul, left_apply, right_apply, rot_mul, mul_comm (a' z)]; simp

/-- A rotation by the tori of the variation. -/
theorem db_rot (lr : LabelRules T) (A : SL) (z : ℂˣ) (V : T.L) : T.δb 0 (T.rot (A, Sl2.dg z) V) = (z : ℂ) • T.rot (A, Sl2.dg z) (T.δb 0 V) := by
  rw [lr.rot_δb, inv_dg]; simp [Fin.sum_univ_two, smul_smul]

/-- The fields of dimension `n` and right weight `r`. -/
def RWt (T : GoT.Theory) (n : ℕ) (r : ℤ) : Submodule ℂ T.L where
  carrier := {V | V ∈ T.dim n ∧ Sl2.Wt (right T) r V}
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, fun z => by rw [map_add, ha.2, hb.2, smul_add]⟩
  zero_mem' := ⟨zero_mem _, fun z => by simp⟩
  smul_mem' c _ ha := ⟨Submodule.smul_mem _ _ ha.1, fun z => by rw [map_smul, ha.2, smul_comm]⟩

theorem rw_left (ro : LabelRotations T) {n : ℕ} {r : ℤ} (A : SL) {V : T.L} (h : V ∈ RWt T n r) : left T A V ∈ RWt T n r :=
  ⟨ro.rot_dim _ _ _ h.1, fun z => by
    have := h.2 z
    rw [right_apply] at this
    rw [right_apply, left_apply, rot_mul, show ((1 : SL), Sl2.dg z) * (A, 1) = (A, 1) * (1, Sl2.dg z) by simp, ← rot_mul, this, map_smul]⟩

theorem rw_finite (sp : LabelSpaces T) (n : ℕ) (r : ℤ) : FiniteDimensional ℂ (RWt T n r) :=
  haveI := sp.dim_finite n
  Submodule.finiteDimensional_of_le (S₂ := T.dim n) fun _ h => h.1

end Recon.Free
