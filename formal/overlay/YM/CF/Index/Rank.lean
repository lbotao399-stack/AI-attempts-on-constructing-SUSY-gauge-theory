import YM.CF.Index.Improved

/-! # The rank identity for the improved projector -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Index.Section
open Lattice Lat Cube SU Join
open scoped Matrix.Norms.L2Operator MatrixOrder Topology BigOperators Kronecker Matrix
attribute [local instance] opCStarAlgebra

section Abstract
variable {n k : Type} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype k] [DecidableEq k] [Nonempty k]
lemma norm_of_sq {A : Op n} (h : IsSelfAdjoint A) (g : ‖A*A-1‖ ≤ 1/2) : ‖A‖ ≤ 2 := by
  have e : ‖A‖*‖A‖=‖A*A‖ := by rw [← CStarRing.norm_star_mul_self,h.star_eq]
  have b := norm_le_norm_sub_add (A*A) 1; rw [norm_one] at b; nlinarith [norm_nonneg A]
lemma safe_of_sq {A : Op n} (h : IsSelfAdjoint A) (g : ‖A*A-1‖ ≤ 1/2) : Safe A := by
  refine ⟨h,(norm_of_sq h g).trans (by norm_num),?_⟩
  have s : IsSelfAdjoint (A*A-1) := by rw [isSelfAdjoint_iff,star_sub,star_mul,h.star_eq,star_one]
  have b := op_ge_neg_scalar s g
  rw [sq]; rw [le_sub_iff_add_le] at b; exact le_trans (le_of_eq (by module)) b
lemma iso_norm {S : Matrix n k ℂ} (h : Sᴴ*S=1) : ‖S‖ ≤ 1 := by
  have e := Matrix.l2_opNorm_conjTranspose_mul_self S
  rw [h,norm_one] at e; nlinarith [norm_nonneg S]
lemma sandwich {S : Matrix n k ℂ} (h : Sᴴ*S=1) (X : Op k) : ‖S*X*Sᴴ‖ ≤ ‖X‖ := by
  have a := iso_norm h
  have b : ‖Sᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact a
  calc ‖S*X*Sᴴ‖ ≤ ‖S*X‖*‖Sᴴ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖S‖*‖X‖)*1 := mul_le_mul (Matrix.l2_opNorm_mul _ _) b (norm_nonneg _) (by positivity)
    _ ≤ (1*‖X‖)*1 := by gcongr
    _ = ‖X‖ := by ring
lemma sandwich' {S : Matrix n k ℂ} (h : Sᴴ*S=1) (X : Op n) : ‖Sᴴ*X*S‖ ≤ ‖X‖ := by
  have a := iso_norm h
  have b : ‖Sᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact a
  calc ‖Sᴴ*X*S‖ ≤ ‖Sᴴ*X‖*‖S‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Sᴴ‖*‖X‖)*1 := mul_le_mul (Matrix.l2_opNorm_mul _ _) a (norm_nonneg _) (by positivity)
    _ ≤ (1*‖X‖)*1 := by gcongr
    _ = ‖X‖ := by ring
/-- A subrepresentation inherits the gap. -/
lemma gap_down {S : Matrix n k ℂ} (h : Sᴴ*S=1) {A : Op n} {B : Op k} (c : Carry S A B) : ‖B*B-1‖ ≤ ‖A*A-1‖ := by
  have e : B*B-1=Sᴴ*(A*A-1)*S := by
    have d := (c.mul c).sub Carry.one; unfold Carry at d
    rw [Matrix.mul_assoc,d,← Matrix.mul_assoc,h,Matrix.one_mul]
  rw [e]; exact sandwich' h _
/-- The trace of a projector on the range of an embedding. -/
lemma trace_carry {S : Matrix n k ℂ} (h : Sᴴ*S=1) {P : Op n} {Q : Op k} (c : Carry S P Q) (hQ : IsIdempotentElem Q) :
    (P*(S*Sᴴ)).trace=(Q.rank:ℂ) := by
  unfold Carry at c
  rw [← Matrix.mul_assoc,c,Matrix.trace_mul_comm,← Matrix.mul_assoc,h,Matrix.one_mul]; exact trace_rank hQ
lemma spread_iso (N : Side) {J : Matrix n k ℂ} (h : Jᴴ*J=1) : (spread N J)ᴴ*spread N J=1 := by
  rw [spread_star,spread_mul,h,spread_one]
/-- If `A` and `B` are close after a rotation and `B` has a gap, then the ranks agree. -/
lemma rank_of_near {A B : Op n} (G : UNI n) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (gB : ‖B*B-1‖ ≤ 1/4)
    {r : ℝ} (hr : r ≤ 1/100000) (h : Skew G.val A B r) : ‖A*A-1‖ ≤ 1/2 ∧ (projector A).rank=(projector B).rank := by
  have h0 : 0 ≤ r := (norm_nonneg _).trans h
  set C := twist G B with hC
  have cC : IsSelfAdjoint C := by rw [isSelfAdjoint_iff,hC,← map_star,hB.star_eq]
  have eC : C*C-1=twist G (B*B-1) := by rw [map_sub,map_mul,map_one]
  have gC : ‖C*C-1‖ ≤ 1/4 := by rw [eC,twist_norm]; exact gB
  have nC := norm_of_sq cC (gC.trans (by norm_num))
  have d : ‖A-C‖ ≤ r := by rw [hC,twist_sub]; exact h
  have nA : ‖A‖ ≤ 2+r := by have := norm_le_norm_sub_add A C; linarith
  have gA : ‖A*A-1‖ ≤ 1/2 := by
    rw [show A*A-1=A*(A-C)+(A-C)*C+(C*C-1) by noncomm_ring]
    have a : ‖A*(A-C)‖ ≤ (2+r)*r := (norm_mul_le _ _).trans (mul_le_mul nA d (norm_nonneg _) (by linarith))
    have b : ‖(A-C)*C‖ ≤ r*2 := (norm_mul_le _ _).trans (mul_le_mul d nC (norm_nonneg _) h0)
    have := norm_add_le (A*(A-C)+(A-C)*C) (C*C-1); have := norm_add_le (A*(A-C)) ((A-C)*C)
    nlinarith
  refine ⟨gA,?_⟩
  have sA := safe_of_sq hA gA
  have sB := safe_of_sq hB (gB.trans (by norm_num))
  have near : ‖projector A-twist G (projector B)‖<1 := by
    rw [projector_twist sB]
    apply (sA.proj_near (sB.twisted G)).trans_lt
    have : ‖A-twist G B‖ ≤ r := d
    linarith
  have hp : IsStarProjection (twist G (projector B)) := by rw [projector_twist sB]; exact (sB.twisted G).projection
  exact (rank_near hp sA.projection near).trans (rank_twist G _)
end Abstract

variable {N : Side} (x : Bkg (More N)) (f : Cover → Op SpinIdx)
/-- One coordinate of a trivial representation. -/
def coord (k : Type) [DecidableEq k] (b : k) : Matrix k Unit ℂ := Matrix.of fun a _ => if a=b then 1 else 0
lemma coord_iso {k : Type} [Fintype k] [DecidableEq k] (b : k) : (coord k b)ᴴ*coord k b=1 := by
  ext i j; simp [coord,Matrix.mul_apply]
lemma coord_sum {k : Type} [Fintype k] [DecidableEq k] : ∑ b, coord k b*(coord k b)ᴴ=1 := by
  ext i j; simp [coord,Matrix.sum_apply,Matrix.mul_apply,Matrix.one_apply]
lemma spread_sum {ι : Type} {n k : Type} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] (s : Finset ι) (J : ι → Matrix n k ℂ) :
    ∑ i∈s, spread N (J i)=spread N (∑ i∈s, J i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext ⟨x,i⟩ ⟨y,j⟩; simp [spread]
  | insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,spread_add,ih]
/-- In trivial representations the kernel squares to one as soon as it does so in one of them. -/
lemma trivial_sq {m k : Type} [Fintype m] [DecidableEq m] [Nonempty m] [Fintype k] [DecidableEq k] [Nonempty k] (hf : Summable fun z => ‖f z‖)
    (h : improved (1 : E →* UNI m) x f*improved (1 : E →* UNI m) x f=1) :
    improved (1 : E →* UNI k) x f*improved (1 : E →* UNI k) x f=1 := by
  have t (l : Type) [Fintype l] [DecidableEq l] [Nonempty l] (b : l) : Carry (spread N (coord l b)) (improved (1 : E →* UNI l) x f) (improved (1 : E →* UNI Unit) x f) :=
    carry_improved x f hf fun g => by change (1 : Op l)*_=_*(1 : Op Unit); rw [Matrix.one_mul,Matrix.mul_one]
  have u : improved (1 : E →* UNI Unit) x f*improved (1 : E →* UNI Unit) x f=1 := by
    have d := gap_down (spread_iso N (coord_iso (Classical.arbitrary m))) (t m _)
    rw [h,sub_self,norm_zero] at d; exact sub_eq_zero.mp (norm_le_zero_iff.mp d)
  rw [← Matrix.mul_one (_*_),← spread_one N,← coord_sum,← spread_sum,Matrix.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have d := (t k b).mul (t k b); unfold Carry at d
  rw [← spread_mul,← Matrix.mul_assoc,d,u,Matrix.mul_one]
lemma roll_one : spread N inAd*(spread N inAd)ᴴ+spread N inOne*(spread N inOne)ᴴ=1 := by
  rw [spread_star,spread_star,spread_mul,spread_mul,← spread_add,roll_split,spread_one]
lemma quad_one : ∑ a, spread N (inF a)*(spread N (inF a))ᴴ=1 := by
  simp only [spread_star,spread_mul]; rw [spread_sum,quad_split,spread_one]

/-- **Rank identity for path kernels.** -/
theorem index_paths {v : Site (More N) → Vect} {d : ℝ} (hs : Slow x v d) (hv : ∀ y, ‖v y‖=1)
    (hf : Summable fun z => ‖f z‖) (hm : Summable fun z => ‖f z‖*(8*Laurent.size z))
    (hd : 2*((∑' z, ‖f z‖*(8*Laurent.size z))*d) ≤ 1/100000)
    (hA : ‖improved matter x f*improved matter x f-1‖ ≤ 1/4)
    (h1 : improved (1 : E →* UNI Slot) x f*improved (1 : E →* UNI Slot) x f=1) :
    (projector (improved matter x f)).rank+(projector (improved (1 : E →* UNI (Option Pair)) x f)).rank=
      4*(projector (improved firstF x f)).rank := by
  have hO := trivial_sq x f (k:=Option Pair) hf h1
  have cA := carry_improved x f hf (J:=inAd) ad_turn
  have cO := carry_improved x f hf (J:=inOne) one_turn
  have cF (a) := carry_improved x f hf (J:=inF a) (F_turn a)
  have iA := spread_iso N ad_iso
  have iO := spread_iso N one_iso
  have iF (a) := spread_iso N (F_iso a)
  have gR : ‖improved roll x f*improved roll x f-1‖ ≤ 1/4 := by
    have a := (cA.mul cA).sub Carry.one; have b := (cO.mul cO).sub Carry.one; unfold Carry at a b
    have e : improved roll x f*improved roll x f-1=
        spread N inAd*(improved matter x f*improved matter x f-1)*(spread N inAd)ᴴ := by
      have o : improved roll x f*improved roll x f-1=(improved roll x f*improved roll x f-1)*
          (spread N inAd*(spread N inAd)ᴴ+spread N inOne*(spread N inOne)ᴴ) := by rw [roll_one,Matrix.mul_one]
      rw [o,Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,a,b,hO,sub_self,Matrix.mul_zero,Matrix.zero_mul,add_zero]
    rw [e]; exact (sandwich iA _).trans hA
  obtain ⟨G,hG⟩ : ∃ G : UNI (Tx N Eight), G.val=Gfield (fun i : Site N => clutch (v (node i))) :=
    ⟨⟨_,G_unit _ fun i => clutch_mem (hv _)⟩,rfl⟩
  obtain ⟨gQ,e⟩ := rank_of_near G (improved_self x f quad) (improved_self x f roll) gR hd (improved_near f hs hf hm G hG)
  have sR := safe_of_sq (improved_self x f roll) (gR.trans (by norm_num))
  have sQ := safe_of_sq (improved_self x f quad) gQ
  have sA := safe_of_sq (improved_self x f matter) (hA.trans (by norm_num))
  have sO := safe_of_sq (improved_self x f (1 : E →* UNI (Option Pair))) (by rw [hO,sub_self,norm_zero]; norm_num)
  have sF := safe_of_sq (improved_self x f firstF) ((gap_down (iF (.inl 0)) (cF (.inl 0))).trans gQ)
  have l : ((projector (improved roll x f)).rank:ℂ)=(projector (improved matter x f)).rank+(projector (improved (1 : E →* UNI (Option Pair)) x f)).rank := by
    rw [← trace_rank sR.projection.isIdempotentElem,← trace_carry iA (cA.projector sR sA) sA.projection.isIdempotentElem,
      ← trace_carry iO (cO.projector sR sO) sO.projection.isIdempotentElem,← Matrix.trace_add,← Matrix.mul_add,roll_one,Matrix.mul_one]
  have r : ((projector (improved quad x f)).rank:ℂ)=4*(projector (improved firstF x f)).rank := by
    rw [← trace_rank sQ.projection.isIdempotentElem,← Matrix.mul_one (YM.CF.projector _),← quad_one,Matrix.mul_sum,Matrix.trace_sum]
    simp only [trace_carry (iF _) ((cF _).projector sQ sF) sF.projection.isIdempotentElem]
    rw [Finset.sum_const]; simp
  rw [e] at r; rw [l] at r; exact_mod_cast r
end YM.CF.Index.Section
