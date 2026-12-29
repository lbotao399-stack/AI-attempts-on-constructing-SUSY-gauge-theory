import YM.CF.Index.Turns
import YM.CF.Index.Section.Prism

/-! # The index of the adjoint overlap operator is a multiple of four

The rank of the chiral projector of the adjoint kernel is the same modulo four for every
admissible `SU(2)` lattice gauge field. In the continuum this is the statement that an
instanton carries four gluino zero modes. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Index.Section
open Lattice Lat Cube SU Join
open scoped Matrix.Norms.L2Operator MatrixOrder Topology BigOperators Kronecker Matrix
attribute [local instance] opCStarAlgebra

/-- The projector of one representation. -/
abbrev sea {n : Type} [Fintype n] [DecidableEq n] {N : Side} (R : E →* UNI n) (U : Bkg N) (cut : Site N) :=
  projector (frame R U cut).H

theorem rank_ad {N : Side} (cut : Site N) (U : Bkg N) (hR : PlaqBound roll U (1/60)) (hS : PlaqBound quad U (1/60))
    (hA : PlaqBound matter U (1/60)) (hF : PlaqBound firstF U (1/60)) (h : (sea quad U cut).rank=(sea roll U cut).rank) :
    (sea matter U cut).rank+(sea (1 : E →* UNI (Option Pair)) U cut).rank=4*(sea firstF U cut).rank := by
  have h1 : PlaqBound (1 : E →* UNI (Option Pair)) U (1/60) := fun x i j _ => by
    change ‖(1 : Op _)-1‖ ≤ _; rw [sub_self,norm_zero]; norm_num
  have a := trace_part roll matter inAd ad_turn cut U ad_iso hR hA
  have b := trace_part roll 1 inOne one_turn cut U one_iso hR h1
  have c (i) := trace_part quad firstF (inF i) (F_turn i) cut U (F_iso i) hS hF
  have l : ((sea roll U cut).rank:ℂ)=(sea matter U cut).rank+(sea (1 : E →* UNI (Option Pair)) U cut).rank := by
    rw [← trace_rank (band roll U cut hR).projection.isIdempotentElem,← a,← b,← Matrix.trace_add,← Matrix.mul_add,
      ← spread_add,roll_split,spread_one,Matrix.mul_one]
  have r : ((sea quad U cut).rank:ℂ)=4*(sea firstF U cut).rank := by
    have e : ∑ i, spread N (inF i*(inF i)ᴴ)=1 := by
      have g (s : Finset (Fin 2 ⊕ Fin 2)) : ∑ i∈s, spread N (inF i*(inF i)ᴴ)=spread N (∑ i∈s, inF i*(inF i)ᴴ) := by
        classical
        induction s using Finset.induction_on with
        | empty => ext ⟨x,i⟩ ⟨y,j⟩; simp [spread]
        | insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,spread_add,ih]
      rw [g,quad_split,spread_one]
    rw [← trace_rank (band quad U cut hS).projection.isIdempotentElem,← Matrix.mul_one (YM.CF.projector _),← e,Matrix.mul_sum,Matrix.trace_sum]
    simp only [c]; rw [Finset.sum_const]; simp
  rw [h] at r; rw [l] at r; exact_mod_cast r

/-- The two eight-dimensional representations move little when `F` does. -/
lemma kron_left (A : Op F) : ‖A ⊗ₖ (1 : Op F)‖ ≤ ‖A‖ := by
  let f : Op F →⋆ₐ[ℂ] Op Pair :=
    { toFun := fun A => A ⊗ₖ (1 : Op F)
      map_one' := Matrix.one_kronecker_one
      map_mul' := fun A B => by rw [op_kron_mul,mul_one]
      map_zero' := Matrix.zero_kronecker _
      map_add' := fun A B => Matrix.add_kronecker ..
      commutes' := fun c => by rw [Algebra.algebraMap_eq_smul_one,Matrix.smul_kronecker,Matrix.one_kronecker_one,Algebra.algebraMap_eq_smul_one]
      map_star' := fun A => by rw [op_star_kron,star_one] }
  exact NonUnitalStarAlgHom.norm_apply_le f A
lemma both_le (A B : Op Pair) : ‖both A B‖ ≤ max ‖A‖ ‖B‖ := by
  let f : (Op Pair × Op Pair) →⋆ₐ[ℂ] Op Eight :=
    { toFun := fun x => both x.1 x.2
      map_one' := both_one
      map_mul' := fun x y => (both_mul ..).symm
      map_zero' := by ext (x|x) (y|y) <;> simp [both]
      map_add' := fun x y => by ext (x|x) (y|y) <;> simp [both]
      commutes' := fun c => by
        simp only [Algebra.algebraMap_eq_smul_one]
        ext (x|x) (y|y) <;> simp [both,Matrix.one_apply]
      map_star' := fun x => (star_both ..).symm }
  exact NonUnitalStarAlgHom.norm_apply_le f (A,B)
lemma cc_near (A : Op F) : ‖cc A-1‖=‖A-1‖ := by
  rw [show cc A-1=cc (A-1) by rw [cc_sub,cc_one]]
  generalize A-1=X
  obtain ⟨V,d,h⟩ := spectral_exists (star X*X) (by rw [isSelfAdjoint_iff,star_mul,star_star])
  have e : ‖cc X‖^2=‖X‖^2 := by
    rw [sq,sq,← CStarRing.norm_star_mul_self,← CStarRing.norm_star_mul_self,← cc_star,← cc_mul,h,cc_spectral]
    simp only [spectral,twist_norm]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e
lemma both_near (A B : Op Pair) : ‖both A B-1‖ ≤ max ‖A-1‖ ‖B-1‖ := by
  have e : both A B-1=both (A-1) (B-1) := by
    ext (x|x) (y|y) <;> simp [both,Matrix.one_apply]
  rw [e]; exact both_le _ _
lemma quad_near (g : E) : ‖(quad g).val-1‖ ≤ ‖fund g-1‖ := by
  change ‖both ((1 : Op F) ⊗ₖ fund g) (cc (fund g) ⊗ₖ 1)-1‖ ≤ _
  apply (both_near _ _).trans (max_le _ _)
  · rw [← Matrix.one_kronecker_one (m:=F) (n:=F),← op_kron_sub]; exact replicas_bound _
  rw [show cc (fund g) ⊗ₖ (1 : Op F)-1=(cc (fund g)-1) ⊗ₖ (1 : Op F) by
    ext ⟨x,i⟩ ⟨y,j⟩; simp only [Matrix.sub_apply,Matrix.kronecker_apply,Matrix.one_apply,Prod.mk.injEq]; split_ifs <;> simp_all]
  exact (kron_left _).trans (cc_near _).le
lemma roll_near (g : E) : ‖(roll g).val-1‖ ≤ 2*‖fund g-1‖ := by
  have hp : 0 ≤ ‖fund g-1‖ := norm_nonneg _
  change ‖both (cc (fund g) ⊗ₖ fund g) 1-1‖ ≤ _
  apply (both_near _ _).trans (max_le _ (by rw [sub_self,norm_zero]; positivity))
  have e : cc (fund g) ⊗ₖ fund g-1=((cc (fund g)-1) ⊗ₖ (1 : Op F))*((1 : Op F) ⊗ₖ fund g)+(1 : Op F) ⊗ₖ (fund g-1) := by
    rw [op_kron_mul,mul_one,one_mul,op_kron_sub,Matrix.one_kronecker_one]
    ext ⟨x,i⟩ ⟨y,j⟩; simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.kronecker_apply]; ring
  rw [e,two_mul]
  apply (norm_add_le _ _).trans (add_le_add _ (replicas_bound _))
  have hu : ‖(1 : Op F) ⊗ₖ fund g‖ ≤ 1 := (replicas_bound _).trans (CStarRing.norm_of_mem_unitary (fund_U g)).le
  apply (norm_mul_le _ _).trans
  exact (mul_le_of_le_one_right (norm_nonneg _) hu).trans ((kron_left _).trans (cc_near _).le)

/-- A section slow on the fine lattice is slow on the sublattice, along products of two links. -/
lemma Slow.descend {N : Side} {U : Bkg (More N)} {v : Site (More N) → Vect} {e : ℝ} (g : Slow U v e) :
    Slow (links U) (v ∘ node) (2*e) := fun x i => by
  have a := g (node x) i
  have b := g (node x+step i) i
  have c : turn (links U (x,i)) ((v ∘ node) (x+step i))-(v ∘ node) x=
      turn (U (node x,i)) (turn (U (node x+step i,i)) (v (node x+step i+step i))-v (node x+step i))+
        (turn (U (node x,i)) (v (node x+step i))-v (node x)) := by
    rw [turn_sub,sub_add_sub_cancel]; simp only [Function.comp_apply,after,links,turn_seq]
  rw [c]
  calc _ ≤ _ := norm_add_le _ _
    _ < e+e := by rw [turn_norm]; exact add_lt_add b a
    _ = 2*e := (two_mul e).symm
/-- The slowness at which the ranks agree. -/
def slowness : ℝ := (same_rank roll quad clutch clutch_cont (fun _ => clutch_mem) clutch_turn).choose
lemma slowness_pos : 0<slowness := (same_rank roll quad clutch clutch_cont (fun _ => clutch_mem) clutch_turn).choose_spec.1
/-- The block size `B` and the plaquette bound `e` allow the comparison. -/
def Ample (B : Side) (e : ℝ) : Prop := 0≤e ∧ 512*e ≤ 1/60 ∧ enoughV B e (slowness/2)
lemma ample_exists : ∃ o : ℕ, ∀ (B : Side), o≤B.val → ∃ e:ℝ, 0<e ∧ ∀ k:ℝ, 0≤k → k≤e → Ample B k := by
  obtain ⟨o,H⟩ := scalable (slowness/2) (half_pos slowness_pos)
  refine ⟨o,?_⟩; intro B h; obtain ⟨e,g,h⟩ := H B h; refine ⟨min e (1/30720),lt_min g (by norm_num),?_⟩
  intro k hx hk; refine ⟨hx,?_,h k (hk.trans (min_le_left ..))⟩; have he := hk.trans (min_le_right ..); linarith
/-- Every admissible field has a slow unit section of `F ⊕ F`. -/
lemma section_exists (m B : Side) {e d : ℝ} (he : 0≤e) (U : Bkg (Domain m B)) (h : Guard U e) (hc : enoughV B e d) :
    ∃ v : Site (Domain m B) → Vect, (∀ x, ‖v x‖=1) ∧ Slow U v d := by
  classical
  let y : ArrayF m := fun _ => Classical.arbitrary Ballot
  obtain ⟨v,g⟩ := extensions m B U (Finset.univ : Finset Unit) (fun _ => y) (fun _ => ∅) 0 (by simp) (by intro; simp [ending]) (fun _ _ a h => by simp at h)
  have hv := g () (Finset.mem_univ ()); rw [insert_empty_eq] at hv
  have hs : ∀ i∉({0} : Finset Row), (Pi.single 0 1 : Sq) i=0 := fun i hi => by
    rw [Pi.single_apply,if_neg (fun h => hi (Finset.mem_singleton.mpr h))]
  exact ⟨_,paint_unit (dirac_prob 0) he h hv hs hc,paint_slow (dirac_prob 0) he h hv hs hc⟩

/-- **Index theorem.** For an admissible `SU(2)` field the rank of the adjoint chiral projector
plus the rank of the free projector on five neutral fields is four times the rank of the
projector in the defining representation. -/
theorem index_four {m B : Side} {e : ℝ} (b : Ample B e) (U : Bkg (Domain m B)) (h : Guard U e) (cut : Site (CSide m B)) :
    (sea matter (links U) cut).rank+(sea (1 : E →* UNI (Option Pair)) (links U) cut).rank=4*(sea firstF (links U) cut).rank := by
  obtain ⟨v,hv,hs⟩ := section_exists m B b.1 U h b.2.2
  have hg := h.children b.1
  have hq : PlaqBound quad (links U) (1/60) := fun x i j n => (quad_near _).trans ((hg.1 x i j n).trans (by linarith [b.1,b.2.1]))
  have hr : PlaqBound roll (links U) (1/60) := fun x i j n =>
    (roll_near _).trans ((mul_le_mul_of_nonneg_left (hg.1 x i j n) zero_le_two).trans (by linarith [b.2.1]))
  have hd : Slow (links U) (v ∘ node) slowness := by
    have := Slow.descend hs; rwa [mul_div_cancel₀ _ (two_ne_zero)] at this
  exact rank_ad cut _ hr hq (hg.shrink (by linarith [b.1,b.2.1])).2 (hg.shrink (by linarith [b.1,b.2.1])).1
    ((same_rank roll quad clutch clutch_cont (fun _ => clutch_mem) clutch_turn).choose_spec.2 _ cut _ _ hr hq (fun x => hv _) hd)
/-- The adjoint index is constant modulo four on the space of admissible fields. -/
theorem index_mod_four {m B : Side} {e : ℝ} (b : Ample B e) (U V : Bkg (Domain m B)) (h : Guard U e) (g : Guard V e)
    (cut : Site (CSide m B)) : (sea matter (links U) cut).rank ≡ (sea matter (links V) cut).rank [MOD 4] := by
  have t : sea (1 : E →* UNI (Option Pair)) (links U) cut=sea (1 : E →* UNI (Option Pair)) (links V) cut := by
    unfold sea; rw [show frame (1 : E →* UNI (Option Pair)) (links U) cut=frame (1 : E →* UNI (Option Pair)) (links V) cut from rfl]
  have a := index_four b U h cut; have c := index_four b V g cut
  rw [t] at a; unfold Nat.ModEq; omega
end YM.CF.Index.Section
