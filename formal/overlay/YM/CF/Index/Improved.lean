import YM.CF.Index.Paths

/-! # The index theorem for kernels built from path transports

`improved R` is natural in the representation `R` and, along a slow section, `improved quad`
and `improved roll` are intertwined up to a small error. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Index.Section
open Lattice Lat Cube SU Join
open Tulip (leap leap_end leap_dim)
open Rush (wrap wind)
open scoped Matrix.Norms.L2Operator MatrixOrder Topology BigOperators Kronecker Matrix
attribute [local instance] opCStarAlgebra
variable {N : Side} (x : Bkg (More N)) (f : Cover → Op SpinIdx)

/-! ### Subrepresentations -/
section Parts
variable {n k : Type} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype k] [DecidableEq k] [Nonempty k]
variable {R : E →* UNI n} {T : E →* UNI k} {J : Matrix n k ℂ}
lemma Carry.tsum {ι : Type*} {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] {M : Matrix a b ℂ}
    {A : ι → Op a} {B : ι → Op b} (hA : Summable A) (hB : Summable B) (h : ∀ i, Carry M (A i) (B i)) : Carry M (∑' i, A i) (∑' i, B i) := by
  let l : Op a →ₗ[ℂ] Matrix a b ℂ :=
    { toFun := fun X => X*M, map_add' := fun X Y => Matrix.add_mul X Y M, map_smul' := fun c X => Matrix.smul_mul c X M }
  let r : Op b →ₗ[ℂ] Matrix a b ℂ :=
    { toFun := fun X => M*X, map_add' := fun X Y => Matrix.mul_add M X Y, map_smul' := fun c X => Matrix.mul_smul M c X }
  have e : (∑' i, A i)*M=∑' i, A i*M := l.toContinuousLinearMap.map_tsum hA
  have g : M*(∑' i, B i)=∑' i, M*B i := r.toContinuousLinearMap.map_tsum hB
  unfold Carry at *; rw [e,g]; exact tsum_congr h
lemma carry_layer (h : ∀ g, (R g).val*J=J*(T g).val) (o z) : Carry (spread N J) (layer R x f o z) (layer T x f o z) :=
  carry_jump _ fun i => by
    rw [Matrix.smul_mul,Matrix.mul_smul,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,h,Matrix.one_mul,Matrix.mul_one]
lemma carry_layer_star (h : ∀ g, (R g).val*J=J*(T g).val) (o z) : Carry (spread N J) (star (layer R x f o z)) (star (layer T x f o z)) := by
  have e (g : E) : star (R g).val=(R g⁻¹).val := by rw [map_inv]; rfl
  have e' (g : E) : star (T g).val=(T g⁻¹).val := by rw [map_inv]; rfl
  unfold layer; rw [jump_star,jump_star]
  refine carry_jump _ fun i => ?_
  rw [star_smul,star_smul,op_star_kron,op_star_kron,e,e',Matrix.smul_mul,Matrix.mul_smul,← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul,h,Matrix.one_mul,Matrix.mul_one]
/-- The kernel of a subrepresentation is the restriction of the kernel. -/
lemma carry_improved (hf : Summable fun z => ‖f z‖) (h : ∀ g, (R g).val*J=J*(T g).val) :
    Carry (spread N J) (improved R x f) (improved T x f) := by
  have a : Carry (spread N J) (kern R x f) (kern T x f) :=
    (Carry.sum _ fun o => Carry.tsum (layer_sum R x f hf o) (layer_sum T x f hf o) (carry_layer x f h o)).smul _
  have st {m : Type} [Fintype m] [DecidableEq m] [Nonempty m] (S : E →* UNI m) :
      star (kern S x f)=(Fintype.card Lattice.Order:ℝ)⁻¹ • ∑ o, ∑' z, star (layer S x f o z) := by
    unfold kern; rw [star_smul,star_sum]; simp only [tsum_star,star_trivial]
  have b : Carry (spread N J) (star (kern R x f)) (star (kern T x f)) := by
    rw [st,st]
    exact (Carry.sum _ fun o => Carry.tsum (layer_sum R x f hf o).star (layer_sum T x f hf o).star (carry_layer_star x f h o)).smul _
  exact (a.add b).sub Carry.one
end Parts

/-! ### Comparison along a slow section -/
section Near
variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
lemma improved_self (R : E →* UNI n) : IsSelfAdjoint (improved R x f) := by
  unfold improved; rw [isSelfAdjoint_iff,star_sub,star_add,star_star,star_one,add_comm]
variable {x} {v : Site (More N) → Vect} {d : ℝ}
lemma layer_near (h : Slow x v d) (o z) :
    Skew (Gfield fun i : Site N => clutch (v (node i))) (layer quad x f o z) (layer roll x f o z) (‖f z‖*(8*Laurent.size z*d)) := by
  have hd : 0 ≤ d := (norm_nonneg _).trans (h 0 0).le
  have hj : layer quad x f o z*Gfield (fun i : Site N => clutch (v (node i)))-Gfield (fun i : Site N => clutch (v (node i)))*layer roll x f o z=
      jump (Equiv.addRight (wrap N z)) (fun i => wind i z • (f z ⊗ₖ
        ((clutch (turn (along x o z i) (v (node (i+wrap N z))))-clutch (v (node i)))*(roll (along x o z i)).val))) := by
    unfold Gfield layer
    rw [jump_mul,jump_mul,Equiv.refl_trans,Equiv.trans_refl,← jump_sub]
    apply congrArg (jump (Equiv.addRight (wrap N z))); funext i
    change wind i z • (f z ⊗ₖ (quad (along x o z i)).val)*((1:Op SpinIdx) ⊗ₖ clutch (v (node (i+wrap N z))))-
      ((1:Op SpinIdx) ⊗ₖ clutch (v (node i)))*(wind i z • (f z ⊗ₖ (roll (along x o z i)).val))=_
    rw [Algebra.smul_mul_assoc,Algebra.mul_smul_comm,op_kron_mul,op_kron_mul,mul_one,one_mul,clutch_turn,← smul_sub,← op_kron_sub,sub_mul]
  unfold Skew; rw [hj]
  refine jump_bound _ _ (by positivity) fun i => ?_
  rw [norm_smul,wind_norm,one_mul]
  apply (spin_kron _ _).trans (mul_le_mul_of_nonneg_left _ (norm_nonneg _))
  apply (norm_mul_le _ _).trans
  rw [CStarRing.norm_of_mem_unitary (roll _).property,mul_one,← clutch_sub]
  apply (clutch_norm _).trans
  have w := walk_slow h (leap z o) (node i); rw [leap_end] at w
  apply w.trans (mul_le_mul_of_nonneg_right _ hd); exact_mod_cast leap_dim z o
lemma Skew.tsum {ι : Type*} {m : Type} [Fintype m] [DecidableEq m] [Nonempty m] {G : Op m} {A B : ι → Op m} {r : ι → ℝ} (hA : Summable A) (hB : Summable B)
    (hr : Summable r) (h : ∀ i, Skew G (A i) (B i) (r i)) : Skew G (∑' i, A i) (∑' i, B i) (∑' i, r i) := by
  unfold Skew at *
  rw [← hA.tsum_mul_right,← hB.tsum_mul_left,← (hA.mul_right G).tsum_sub (hB.mul_left G)]
  exact tsum_of_norm_bounded hr.hasSum h
lemma Skew.sum {ι : Type*} {m : Type} [Fintype m] [DecidableEq m] [Nonempty m] {G : Op m} {A B : ι → Op m} {r : ℝ} (s : Finset ι)
    (h : ∀ i, Skew G (A i) (B i) r) : Skew G (∑ i∈s, A i) (∑ i∈s, B i) (s.card*r) := by
  unfold Skew at *
  rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ r fun i _ => h i).trans (by rw [nsmul_eq_mul]))
/-- Along a slow section the kernels of `quad` and `roll` nearly intertwine. -/
lemma improved_near (h : Slow x v d) (hf : Summable fun z => ‖f z‖) (hs : Summable fun z => ‖f z‖*(8*Laurent.size z))
    (G : UNI (Tx N Eight)) (hG : G.val=Gfield fun i : Site N => clutch (v (node i))) :
    Skew G.val (improved quad x f) (improved roll x f) (2*((∑' z, ‖f z‖*(8*Laurent.size z))*d)) := by
  have a (o) : Skew G.val (∑' z, layer quad x f o z) (∑' z, layer roll x f o z) ((∑' z, ‖f z‖*(8*Laurent.size z))*d) := by
    rw [← tsum_mul_right,hG]
    exact Skew.tsum (layer_sum quad x f hf o) (layer_sum roll x f hf o) (hs.mul_right d) fun z => by
      rw [mul_assoc]; exact layer_near f h o z
  have hk : Skew G.val (kern quad x f) (kern roll x f) ((∑' z, ‖f z‖*(8*Laurent.size z))*d) := by
    have b := Skew.sum Finset.univ a
    have hc : 0<(Fintype.card Lattice.Order:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    unfold Skew kern at *
    rw [Algebra.smul_mul_assoc,Algebra.mul_smul_comm,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity)]
    apply (mul_le_mul_of_nonneg_left b (by positivity)).trans
    rw [Finset.card_univ,inv_mul_cancel_left₀ hc.ne']
  have e := (hk.add hk.orth).diff (Skew.one G.val)
  rw [add_zero,← two_mul] at e; exact e
end Near
end YM.CF.Index.Section
