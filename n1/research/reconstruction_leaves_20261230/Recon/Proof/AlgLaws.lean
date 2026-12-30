import Recon.Stmt.Central

/-!
# The node `AlgLaws`

All laws are inductions over the algebra. The bound on invariant vectors needs a stronger statement: for each `k` the norm `‖E_k A v‖` is at most a
constant times a finite sum of norms `‖E_n v‖`, for all smooth `v`. On an invariant vector `E_n v = v`.
Nothing is imported from pull request 1941.
-/

noncomputable section

open scoped ComplexConjugate InnerProductSpace Topology
open Filter GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors

namespace Recon
namespace AlgProof

variable {T : Theory}

theorem gen_mem (V : T.L) {h : Test} (hh : HasCompactSupport h) : T.field V h ∈ Alg T := Algebra.subset_adjoin ⟨V, h, hh, rfl⟩

theorem adj (hF : Fields T) {A : Module.End ℂ T.U.smooth} (mA : A ∈ Alg T) :
    ∃ A' ∈ Alg T, ∀ v w : T.U.smooth, ⟪(w : T.H), (A v : T.H)⟫_ℂ = ⟪(A' w : T.H), (v : T.H)⟫_ℂ := by
  induction mA using Algebra.adjoin_induction with
  | mem A h =>
    obtain ⟨V, h, hh, rfl⟩ := h
    exact ⟨_, gen_mem (T.star V) (h := Deriv.cj h) (hh.comp_left (g := conj) (map_zero _)), hF.field_star V h _ fun _ => rfl⟩
  | algebraMap r =>
    refine ⟨algebraMap ℂ _ (conj r), Subalgebra.algebraMap_mem _ _, fun v w => ?_⟩
    simp only [Module.algebraMap_end_apply, Submodule.coe_smul, inner_smul_left, inner_smul_right, Complex.conj_conj]
  | add A B _ _ a b =>
    obtain ⟨A', mA, a⟩ := a
    obtain ⟨B', mB, b⟩ := b
    refine ⟨A' + B', add_mem mA mB, fun v w => ?_⟩
    simp only [LinearMap.add_apply, Submodule.coe_add, inner_add_left, inner_add_right, a, b]
  | mul A B _ _ a b =>
    obtain ⟨A', mA, a⟩ := a
    obtain ⟨B', mB, b⟩ := b
    exact ⟨B' * A', mul_mem mB mA, fun v w => (a _ _).trans (b _ _)⟩

/-- A finite sum of energy norms. -/
def en (T : Theory) (S : Finset ℕ) (v : T.U.smooth) : ℝ := ∑ n ∈ S, ‖(T.U.energy n v : T.H)‖

theorem en_nonneg (S : Finset ℕ) (v : T.U.smooth) : 0 ≤ en T S v := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem en_mono {S S' : Finset ℕ} (h : S ⊆ S') (v : T.U.smooth) : en T S v ≤ en T S' v :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => norm_nonneg _

/-- The bound for all smooth vectors, which is stable under products. -/
theorem strong_bound (hF : Fields T) {A : Module.End ℂ T.U.smooth} (mA : A ∈ Alg T) :
    ∀ k, ∃ (S : Finset ℕ) (C : ℝ), 0 ≤ C ∧ ∀ v, ‖(T.U.energy k (A v) : T.H)‖ ≤ C * en T S v := by
  induction mA using Algebra.adjoin_induction with
  | mem A h =>
    obtain ⟨V, h, -, rfl⟩ := h
    intro k
    obtain ⟨N, b⟩ := hF.field_bound V
    obtain ⟨C, s, b⟩ := b k
    refine ⟨{k + N}, |C| * s.sup (schwartzSeminormFamily ℂ E4 ℂ) h, mul_nonneg (abs_nonneg _) (apply_nonneg _ _), fun v => ?_⟩
    rw [en, Finset.sum_singleton]
    exact (b h v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (apply_nonneg _ _)) (norm_nonneg _))
  | algebraMap r =>
    refine fun k => ⟨{k}, ‖r‖, norm_nonneg _, fun v => ?_⟩
    rw [en, Finset.sum_singleton, Module.algebraMap_end_apply, map_smul, Submodule.coe_smul, norm_smul]
  | add A B _ _ a b =>
    intro k
    obtain ⟨S, C, c0, a⟩ := a k
    obtain ⟨S', C', c0', b⟩ := b k
    refine ⟨S ∪ S', C + C', add_nonneg c0 c0', fun v => ?_⟩
    rw [LinearMap.add_apply, map_add, Submodule.coe_add, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ((a v).trans ?_) ((b v).trans ?_))
    · exact mul_le_mul_of_nonneg_left (en_mono Finset.subset_union_left v) c0
    · exact mul_le_mul_of_nonneg_left (en_mono Finset.subset_union_right v) c0'
  | mul A B _ _ a b =>
    intro k
    obtain ⟨S, C, c0, a⟩ := a k
    choose Z D d0 b using b
    refine ⟨S.biUnion Z, C * ∑ n ∈ S, D n, mul_nonneg c0 (Finset.sum_nonneg fun n _ => d0 n), fun v => ?_⟩
    refine (a (B v)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ c0
    rw [en, Finset.sum_mul]
    exact Finset.sum_le_sum fun n hn => (b n v).trans (mul_le_mul_of_nonneg_left (en_mono (Finset.subset_biUnion_of_mem Z hn) v) (d0 n))

/-- An invariant vector has energy zero. -/
theorem energy_fix (v : T.U.smooth) (h : (v : T.H) ∈ Fix T.U) (k : ℕ) : T.U.energy k v = v := by
  have g : T.U.gen (EuclideanSpace.single 0 1) v = 0 := by
    ext
    change fderiv ℝ (fun x => T.U.trans x v) 0 _ = 0
    simp [show ∀ x, T.U.trans x (v : T.H) = v from h]
  have p : T.U.P 0 v = 0 := by rw [PoincareRep.P, LinearMap.smul_apply, g, smul_zero]
  induction k with
  | zero => simp [PoincareRep.energy]
  | succ k ih =>
    rw [PoincareRep.energy] at ih ⊢
    rw [pow_succ, Module.End.mul_apply, LinearMap.add_apply, p, Module.End.one_apply, add_zero, ih]

theorem bound (hF : Fields T) {A : Module.End ℂ T.U.smooth} (mA : A ∈ Alg T) :
    ∃ C : ℝ, ∀ v : T.U.smooth, (v : T.H) ∈ Fix T.U → ‖(A v : T.H)‖ ≤ C * ‖(v : T.H)‖ := by
  obtain ⟨S, C, -, b⟩ := strong_bound hF mA 0
  refine ⟨C * S.card, fun v hv => ?_⟩
  have := b v
  simp only [en, energy_fix v hv, Finset.sum_const, nsmul_eq_mul] at this
  rw [mul_assoc]
  simpa [PoincareRep.energy] using this

theorem trans (hF : Fields T) {A : Module.End ℂ T.U.smooth} (mA : A ∈ Alg T) (x : E4) :
    ∃ B ∈ Alg T, ∀ v : T.U.smooth, T.U.trans x (A v) = (B ⟨T.U.trans x v, PoincareRep.trans_mem v.2 x⟩ : T.H) := by
  induction mA using Algebra.adjoin_induction with
  | mem A h =>
    obtain ⟨V, h, hh, rfl⟩ := h
    refine ⟨_, gen_mem V (h := h.compSubConstCLM ℂ x) ?_, hF.field_trans V x h _ fun y => by simp⟩
    exact hh.comp_homeomorph (Homeomorph.subRight x)
  | algebraMap r =>
    refine ⟨algebraMap ℂ _ r, Subalgebra.algebraMap_mem _ _, fun v => ?_⟩
    simp only [Module.algebraMap_end_apply, Submodule.coe_smul, map_smul]
  | add A B _ _ a b =>
    obtain ⟨A', mA, a⟩ := a
    obtain ⟨B', mB, b⟩ := b
    refine ⟨A' + B', add_mem mA mB, fun v => ?_⟩
    simp only [LinearMap.add_apply, Submodule.coe_add, map_add, a, b]
  | mul A B _ _ a b =>
    obtain ⟨A', mA, a⟩ := a
    obtain ⟨B', mB, b⟩ := b
    refine ⟨A' * B', mul_mem mA mB, fun v => (a (B v)).trans ?_⟩
    have e : (⟨T.U.trans x (B v), PoincareRep.trans_mem (B v).2 x⟩ : T.U.smooth) = B' ⟨T.U.trans x v, PoincareRep.trans_mem v.2 x⟩ :=
      Subtype.ext (b v)
    rw [e]; rfl

theorem prod_mem {l : List (T.L × Test)} (hl : ∀ p ∈ l, HasCompactSupport p.2) : (l.map fun p => T.field p.1 p.2).prod ∈ Alg T := by
  refine list_prod_mem fun A hA => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hA
  exact gen_mem p.1 (hl p hp)

/-- A local vector is `A Ω`. -/
theorem of_local {w : T.U.smooth} (hw : w ∈ T.localVectors) : ∃ A ∈ Alg T, A T.Ω = w := by
  let K : Submodule ℂ T.U.smooth := (Subalgebra.toSubmodule (Alg T)).map (LinearMap.applyₗ T.Ω)
  have : T.localVectors ≤ K := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨l, hl, rfl⟩
    exact ⟨_, prod_mem hl, rfl⟩
  obtain ⟨A, mA, e⟩ := this hw
  exact ⟨A, mA, e⟩

theorem vec_local {X : Combo T} (hX : X ∈ cpt T) : (vec (whole T) X : T.U.smooth) ∈ T.localVectors := by
  rw [vec, Finsupp.linearCombination_apply]
  exact Submodule.sum_mem _ fun l hl => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, hX hl, rfl⟩)

/-- Smooth vectors are dense: smear with a test function near the point zero. -/
theorem smooth_dense (v : T.H) {s : ℝ} (s0 : 0 < s) : ∃ w : T.U.smooth, ‖v - w‖ < s := by
  obtain ⟨f, hf⟩ := LocalCore.simultaneous (ι := Unit) T.U (fun _ => v) s s0
  refine ⟨⟨_, Band.smear_mem_smooth T.U f v⟩, ?_⟩
  rw [← dist_eq_norm]
  exact (dist_le_pi_dist (fun _ : Unit => v) (fun _ => Smear.smear T.U f v) ()).trans_lt hf

theorem countable (hL : LabelSpaces T) (hF : Fields T) :
    ∃ A : ℕ → Module.End ℂ T.U.smooth, (∀ n, A n ∈ Alg T) ∧ DenseRange fun n => (A n T.Ω : T.H) := by
  obtain ⟨Z, cZ, sZ, dZ⟩ := countableWords T hL
  have d (v : T.U.smooth) (s : ℝ) (s0 : 0 < s) : ∃ X ∈ Z, ‖(v : T.H) - (vec (whole T) X : T.U.smooth)‖ < s := by
    obtain ⟨X, hX, h⟩ := dZ (whole T) hF v 0 s s0
    exact ⟨X, hX, by simpa [PoincareRep.energy] using h⟩
  obtain ⟨X0, h0, -⟩ := d 0 1 one_pos
  obtain ⟨X, rfl⟩ := cZ.exists_eq_range ⟨X0, h0⟩
  choose A mA hA using fun n => of_local (vec_local (sZ ⟨n, rfl⟩ : X n ∈ cpt T))
  refine ⟨A, mA, Metric.denseRange_iff.mpr fun v s s0 => ?_⟩
  obtain ⟨w, hw⟩ := smooth_dense v (half_pos s0)
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := d w _ (half_pos s0)
  refine ⟨n, ?_⟩
  rw [hA, dist_eq_norm]
  calc _ = ‖(v - w) + ((w : T.H) - (vec (whole T) (X n) : T.U.smooth))‖ := by rw [sub_add_sub_cancel]
    _ < s := by linarith [norm_add_le (v - w) ((w : T.H) - (vec (whole T) (X n) : T.U.smooth))]

end AlgProof

theorem Cen.algLaws : AlgLaws := fun _ hL hF =>
  { adj := fun _ mA => AlgProof.adj hF mA
    bound := fun _ mA => AlgProof.bound hF mA
    trans := fun _ mA x => AlgProof.trans hF mA x
    dense := fun v k s s0 => by
      obtain ⟨w, hw, h⟩ := hF.cyclic v k s s0
      obtain ⟨A, mA, rfl⟩ := AlgProof.of_local hw
      exact ⟨A, mA, h⟩
    countable := AlgProof.countable hL hF }

example : AlgLaws := Cen.algLaws

end Recon
