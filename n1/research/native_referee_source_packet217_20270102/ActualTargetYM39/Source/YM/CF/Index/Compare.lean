import YM.CF.Index.Clutch

/-! # Two kernels with a slow intertwiner have the same index -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Index.Section
open Lattice Lat SU
open scoped Matrix.Norms.L2Operator MatrixOrder Topology BigOperators Kronecker Matrix
attribute [local instance] opCStarAlgebra

section Abstract
variable {n : Type*} [Fintype n] [DecidableEq n]
/-- Two projections at distance less than one have the same rank. -/
lemma rank_le_near [Nonempty n] {P Q : Op n} (hQ : Q*Q=Q) (hq : ‖Q‖≤1) (h : ‖Q-P‖<1) : Q.rank ≤ P.rank := by
  let T : Op n := 1-(Q-P)*Q
  have ht : ‖(Q-P)*Q‖<1 := (norm_mul_le ..).trans_lt ((mul_le_of_le_one_right (norm_nonneg _) hq).trans_lt h)
  have hT : IsUnit T := isUnit_one_sub_of_norm_lt_one ht
  have e : T*Q=P*Q := by unfold T; rw [sub_mul,one_mul,mul_assoc,hQ,sub_mul,hQ,sub_sub_cancel]
  have hr : (T*Q).rank=Q.rank := Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hT)
  rw [← hr,e]; exact Matrix.rank_mul_le_left _ _
lemma proj_norm [Nonempty n] {P : Op n} (h : IsStarProjection P) : ‖P‖≤1 := by
  have e : ‖P‖*‖P‖=‖P‖ := by
    rw [← CStarRing.norm_star_mul_self,h.isSelfAdjoint.star_eq,h.isIdempotentElem.eq]
  by_contra g; push Not at g; nlinarith
lemma rank_near [Nonempty n] {P Q : Op n} (hP : IsStarProjection P) (hQ : IsStarProjection Q) (h : ‖Q-P‖<1) : Q.rank=P.rank :=
  le_antisymm (rank_le_near hQ.isIdempotentElem (proj_norm hQ) h)
    (rank_le_near hP.isIdempotentElem (proj_norm hP) (by rwa [norm_sub_rev]))
lemma rank_twist (U : UNI n) (P : Op n) : (twist U P).rank=P.rank := by
  have h (V : UNI n) : IsUnit V.val.det := (Matrix.isUnit_iff_isUnit_det _).mp (Unitary.toUnits V).isUnit
  rw [twist_formula,show star U.val=(star U).val from rfl,Matrix.rank_mul_eq_left_of_isUnit_det _ _ (h (star U)),Matrix.rank_mul_eq_right_of_isUnit_det _ _ (h U)]

/-- `G` intertwines `A` and `B` up to `r`. -/
def Skew (G : Op n) (A B : Op n) (r : ℝ) := ‖A*G-G*B‖ ≤ r
namespace Skew
variable [Nonempty n]
variable {G : UNI n} {A B C D : Op n} {r s : ℝ}
lemma orth (h : Skew G.val A B r) : Skew G.val (star A) (star B) r := by
  unfold Skew at *; rw [← twist_sub] at *; rw [map_star,← star_sub,norm_star]; exact h
lemma one (G : Op n) : Skew G 1 1 0 := by simp [Skew]
lemma neg {G : Op n} (h : Skew G A B r) : Skew G (-A) (-B) r := by
  unfold Skew at *; rwa [neg_mul,mul_neg,neg_sub_neg,norm_sub_rev]
lemma add {G : Op n} (h : Skew G A B r) (g : Skew G C D s) : Skew G (A+C) (B+D) (r+s) := by
  unfold Skew at *; rw [add_mul,mul_add,add_sub_add_comm]; exact (norm_add_le ..).trans (add_le_add h g)
lemma diff {G : Op n} (h : Skew G A B r) (g : Skew G C D s) : Skew G (A-C) (B-D) (r+s) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]; exact h.add g.neg
lemma times {G : Op n} (h : A*G=G*B) (e : ‖A‖=1) (g : Skew G C D s) : Skew G (A*C) (B*D) s := by
  unfold Skew at *; rw [← mul_assoc G,← h,mul_assoc,mul_assoc,← mul_sub]
  exact (norm_mul_le ..).trans (by rw [e,one_mul]; exact g)
lemma half {G : Op n} (h : Skew G A B (r+r)) : Skew G ((1/2:ℝ) • A) ((1/2:ℝ) • B) r := by
  unfold Skew at *; rw [Algebra.smul_mul_assoc,Algebra.mul_smul_comm,← smul_sub,norm_smul]
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans (le_of_eq (WilsonFrame.half_step r))
lemma collect {G : Op n} (X Y : Fin 4 → Op n) (h : ∀ i, Skew G (X i) (Y i) r) : Skew G (∑ i, X i) (∑ i, Y i) (4*r) := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rw [show 4*r=r+(r+(r+r)) by ring]
  exact (h _).add ((h _).add ((h _).add (h _)))
end Skew
end Abstract

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
/-- A matrix field on the sites, constant in spin. -/
def Gfield {N : Side} (K : Site N → Op n) : Op (Tx N n) :=
  jump (Equiv.refl _) (fun x => (1 : Op SpinIdx) ⊗ₖ K x)
lemma G_unit {N : Side} (K : Site N → Op n) (h : ∀ x, K x ∈ unitary (Op n)) : Gfield K ∈ unitary (Op (Tx N n)) :=
  jump_unitary _ _ fun x => Matrix.kronecker_mem_unitary (unitary _).one_mem (h x)
lemma G_spin {N : Side} (K : Site N → Op n) (A : Op SpinIdx) : spin N n A*Gfield K=Gfield K*spin N n A := by
  simp only [spin,Gfield,jump_mul,Equiv.refl_trans,Equiv.refl_apply,op_kron_mul,one_mul,mul_one]

lemma hop_field (R S : E →* UNI n) (K : Vect → Op n) (hk : ∀ g x, (S g).val*K x=K (turn g x)*(R g).val)
    {N : Side} (cut : Site N) (U : Bkg N) (i : Axis) (x : Site N) (y : Vect) :
    hop S U cut i x*((1:Op SpinIdx) ⊗ₖ K y)=((1:Op SpinIdx) ⊗ₖ K (turn (U (x,i)) y))*hop R U cut i x := by
  unfold hop color
  rw [Algebra.smul_mul_assoc,Algebra.mul_smul_comm,op_kron_mul,op_kron_mul,hk]
lemma sphere_uniform (K : Vect → Op n) (hc : Continuous K) : UniformContinuousOn K {x | ‖x‖=1} := by
  have h : IsCompact {x : Vect | ‖x‖=1} := by
    rw [show {x : Vect | ‖x‖=1}=Metric.sphere 0 1 by ext; simp]; exact isCompact_sphere ..
  exact h.uniformContinuousOn_of_continuous hc.continuousOn
lemma shift_bound (R S : E →* UNI n) (K : Vect → Op n)
    (hk : ∀ g x, (S g).val*K x=K (turn g x)*(R g).val) {N : Side} (cut : Site N) (U : Bkg N) (v : Site N → Vect) (i : Axis)
    {e : ℝ} (hp : 0 ≤ e) (h : ∀ x, ‖K (turn (U (x,i)) (v (x+step i)))-K (v x)‖ ≤ e) :
    Skew (Gfield fun x => K (v x)) (shift S U cut i) (shift R U cut i) e := by
  have hj : shift S U cut i*Gfield (fun x => K (v x))-Gfield (fun x => K (v x))*shift R U cut i=
      jump (advance i) (fun x => ((1:Op SpinIdx) ⊗ₖ (K (turn (U (x,i)) (v (x+step i)))-K (v x)))*hop R U cut i x) := by
    unfold Gfield shift
    rw [jump_mul,jump_mul,Equiv.refl_trans,Equiv.trans_refl,← jump_sub]
    apply congrArg (jump (advance i)); funext x
    rw [op_kron_sub,sub_mul,← hop_field R S K hk]; rfl
  unfold Skew; rw [hj]
  apply jump_bound _ _ hp; intro x
  have hm : ‖hop R U cut i x‖ ≤ 1 := (CStarRing.norm_of_mem_unitary (hop_mem R U cut i x)).le
  apply (norm_mul_le _ _).trans
  apply (mul_le_mul_of_nonneg_left hm (norm_nonneg _)).trans
  rw [mul_one]
  exact (replicas_bound (X:=SpinIdx) _).trans (h x)
lemma shift_field (R S : E →* UNI n) (K : Vect → Op n) (hc : Continuous K)
    (hk : ∀ g x, (S g).val*K x=K (turn g x)*(R g).val) {e : ℝ} (hp : 0<e) :
    ∃ δ:ℝ, 0<δ ∧ ∀ (N : Side) (cut : Site N) (U : Bkg N) (v : Site N → Vect), (∀ x, ‖v x‖=1) → Slow U v δ →
      ∀ i, Skew (Gfield fun x => K (v x)) (shift S U cut i) (shift R U cut i) e := by
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp (sphere_uniform K hc) e hp
  refine ⟨δ,hδ,fun N cut U v hv hs i => shift_bound R S K hk cut U v i hp.le fun x => ?_⟩
  have ht := h _ (show ‖turn (U (x,i)) (v (x+step i))‖=1 from (turn_norm _ _).trans (hv _)) _ (show ‖v x‖=1 from hv x) (by rw [dist_eq_norm]; exact hs x i)
  rw [dist_eq_norm] at ht; exact ht.le
lemma frame_near {N : Side} (R S : E →* UNI n) (cut : Site N) (U : Bkg N) (K : Site N → Op n) {e : ℝ} (G : UNI (Tx N n))
    (hG : G.val=Gfield K) (h : ∀ i, Skew G.val (shift S U cut i) (shift R U cut i) e) :
    Skew G.val (frame S U cut).H (frame R U cut).H (4*(e+e)) := by
  have hs (A : Op SpinIdx) : spin N n A*G.val=G.val*spin N n A := by rw [hG]; exact G_spin K A
  have hi (i) : Skew G.val ((frame S U cut).inc i) ((frame R U cut).inc i) (e+e) := by
    have ht : Skew G.val ((frame S U cut).T i) ((frame R U cut).T i) e := h i
    have hx := (Skew.one G.val).diff (Skew.half (ht.add ht.orth)); rw [zero_add] at hx
    exact hx.add ((Skew.half (ht.diff ht.orth)).times (hs _) ((frame S U cut).gamma_norm _))
  have hb := (Skew.one G.val).neg.add (Skew.collect _ _ hi); rw [zero_add] at hb
  exact hb.times (hs _) (frame S U cut).chir_norm

/-- **Rank comparison.** If `K` is continuous, unitary on unit vectors and intertwines two
representations covariantly, then along a slow unit section the two overlap projectors have the
same rank. The slowness needed does not depend on the lattice. -/
theorem same_rank (R S : E →* UNI n) (K : Vect → Op n) (hc : Continuous K) (hu : ∀ x, ‖x‖=1 → K x ∈ unitary (Op n))
    (hk : ∀ g x, (S g).val*K x=K (turn g x)*(R g).val) :
    ∃ δ:ℝ, 0<δ ∧ ∀ (N : Side) (cut : Site N) (U : Bkg N) (v : Site N → Vect),
      PlaqBound R U (1/60) → PlaqBound S U (1/60) → (∀ x, ‖v x‖=1) → Slow U v δ →
      (projector (frame S U cut).H).rank=(projector (frame R U cut).H).rank := by
  obtain ⟨δ,hδ,h⟩ := shift_field R S K hc hk (e:=1/400000) (by norm_num)
  refine ⟨δ,hδ,?_⟩; intro N cut U v hR hS hv hs
  obtain ⟨G,hG⟩ : ∃ G : UNI (Tx N n), G.val=Gfield (fun x => K (v x)) := ⟨⟨_,G_unit _ fun x => hu _ (hv x)⟩,rfl⟩
  have he := frame_near R S cut U _ G hG (fun i => by rw [hG]; exact h N cut U v hv hs i)
  have sW : Safe (frame S U cut).H := band S U cut hS
  have sV : Safe (frame R U cut).H := band R U cut hR
  generalize (frame S U cut).H=A at he sW ⊢
  generalize (frame R U cut).H=B at he sV ⊢
  have hn : ‖projector A-twist G (projector B)‖ < 1 := by
    rw [projector_twist sV]
    apply (sW.proj_near (sV.twisted G)).trans_lt
    rw [twist_sub]
    apply (mul_le_mul_of_nonneg_left he (show (0:ℝ)≤16400 by norm_num)).trans_lt; norm_num
  have hp : IsStarProjection (twist G (projector B)) := by rw [projector_twist sV]; exact (sV.twisted G).projection
  exact (rank_near hp sW.projection hn).trans (rank_twist G _)
end YM.CF.Index.Section
