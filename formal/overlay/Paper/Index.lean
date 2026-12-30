import Paper.Chiral
import Paper.Link01
import YM.CF.Index.Mod4

/-! # The index of the adjoint field is a multiple of four -/
namespace Paper
open Matrix Complex
open scoped Matrix.Norms.L2Operator ComplexOrder

open YM.CF YM.CF.Lat YM.CF.SU YM.CF.Cube YM.CF.Index.Section
variable {N : ℕ+}
/-- `SU(2)` as the gauge group of the library. -/
def toE : SU2 →* E where
  toFun g := ⟨⟨g.val,(mem_specialUnitaryGroup_iff.mp g.property).1⟩,(mem_specialUnitaryGroup_iff.mp g.property).2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
/-- The library's gauge group as `SU(2)`. -/
def ofE : E →* SU2 where
  toFun g := ⟨fund g,mem_specialUnitaryGroup_iff.mpr ⟨fund_U g,fund_det g⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
lemma of_to (g : SU2) : ofE (toE g)=g := rfl
noncomputable def adE : E →* UNI (Fin 3) := adjointHom.comp ofE
/-- The change of basis on the matter index of the library. -/
noncomputable def basis' : Matrix Slot (Fin 3) ℂ := of fun p j => basis p.2 j
lemma basis_iso : basis'ᴴ*basis'=1 := by
  rw [← basis_unitary]; ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,basis',Matrix.of_apply]
  rw [Fintype.sum_prod_type]; simp
lemma basis_co : basis'*basis'ᴴ=1 := by
  have e : basis*basisᴴ=1 := mul_eq_one_comm.mp basis_unitary
  ext ⟨a,i⟩ ⟨b,j⟩
  have := congrFun (congrFun e i) j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,basis',Matrix.of_apply] at this ⊢
  rw [this]; fin_cases a; fin_cases b; simp [Matrix.one_apply]
lemma basis_turn (g : E) : (matter g).val*basis'=basis'*(adE g).val := by
  have e := matter_is_adjoint g (ofE g).property
  rw [show (adE g).val=adjoint ⟨fund g,(ofE g).property⟩ from rfl]
  ext ⟨a,i⟩ j
  have := congrFun (congrFun e i) j
  simp only [Matrix.mul_apply,basis',Matrix.of_apply] at this ⊢
  rw [Fintype.sum_prod_type,matter_matrix]
  fin_cases a
  simpa [triple] using this

lemma iso_norm {n k : Type} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] (J : Matrix n k ℂ) (h : Jᴴ*J=1) : ‖J‖ ≤ 1 := by
  have e := Matrix.l2_opNorm_conjTranspose_mul_self J
  rw [h] at e
  have o : ‖(1 : Matrix k k ℂ)‖ ≤ 1 := by
    letI : CStarAlgebra (Matrix k k ℂ) := {}
    exact IsStarProjection.norm_le _ (.one _)
  nlinarith [norm_nonneg J]
/-- A subrepresentation is as close to one as the representation. -/
lemma part_near {n k : Type} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] (A : Matrix n n ℂ) (B : Matrix k k ℂ)
    (J : Matrix n k ℂ) (h : Jᴴ*J=1) (e : A*J=J*B) : ‖B-1‖ ≤ ‖A-1‖ := by
  have f : B-1=Jᴴ*(A-1)*J := by
    rw [Matrix.mul_assoc,Matrix.sub_mul,e,Matrix.one_mul,Matrix.mul_sub,← Matrix.mul_assoc,h,Matrix.one_mul]
  have a := iso_norm J h
  have b : ‖Jᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact a
  rw [f]
  calc _ ≤ ‖Jᴴ*(A-1)‖*‖J‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖Jᴴ*(A-1)‖ := mul_le_of_le_one_right (norm_nonneg _) a
    _ ≤ ‖Jᴴ‖*‖A-1‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) b
lemma matter_near (g : E) : ‖(matter g).val-1‖ ≤ 2*‖fund g-1‖ := (part_near _ _ _ ad_iso (ad_turn g)).trans (roll_near g)
lemma adjoint_near (g : SU2) : ‖adjoint g-1‖ ≤ 2*‖g.val-1‖ :=
  (part_near _ _ _ basis_iso (basis_turn (toE g))).trans (matter_near (toE g))

lemma cast_aux (K a : ℕ) : ((2*(a:ℤ) : ℤ) : ZMod K)+1=((2*a+1 : ℕ) : ZMod K) := by push_cast; ring
lemma node_is (x : Lattice N) : node x=fineSite x := by
  haveI : NeZero N.val := ⟨N.pos.ne'⟩
  funext i
  change (((2 • YM.Lattice.lift x : YM.Lattice.Cover) i : ℤ):ZMod (N*2 : ℕ+).val)+1=((2*(x i).val+1 : ℕ):ZMod (N*2 : ℕ+).val)
  have d : (N.val:ℤ) ∣ (x i).valMinAbs-((x i).val:ℤ) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; simp
  obtain ⟨k,hk⟩ := d
  have e : ((2 • YM.Lattice.lift x : YM.Lattice.Cover) i : ℤ)=2*((x i).val:ℤ)+((N*2 : ℕ+).val:ℤ)*k := by
    rw [Pi.smul_apply,nsmul_eq_mul]
    change (2:ℤ)*(x i).valMinAbs=_
    rw [show ((N*2 : ℕ+).val:ℤ)=N.val*2 by simp]
    linear_combination 2*hk
  have z : (((N*2 : ℕ+).val : ℤ) : ZMod (N*2 : ℕ+).val)=0 := by rw [Int.cast_natCast,ZMod.natCast_self]
  rw [e,Int.cast_add,Int.cast_mul ((N*2 : ℕ+).val:ℤ),z,zero_mul,add_zero]
  exact cast_aux _ _
lemma links_is (U : GaugeField (N*2)) : (fun e => ofE (links (fun e => toE (U e)) e))=fermionLinks U := by
  funext ⟨x,i⟩
  change ofE (toE (U (node x,i))*toE (U (node x+YM.Lattice.step i,i)))=_
  rw [map_mul,of_to,of_to,node_is]; rfl

section
variable {M B : ℕ+}
lemma rank_adjoint (V : Bkg N) (cut : Lattice N) (h : PlaqBound matter V (1/60)) (g : PlaqBound adE V (1/60)) :
    (sea matter V cut).rank=(sea adE V cut).rank := by
  have a := trace_part matter adE basis' basis_turn cut V basis_iso h g
  rw [basis_co,spread_one,Matrix.mul_one,trace_rank (band matter V cut h).projection.isIdempotentElem] at a
  exact_mod_cast a
/-- The projector on the positive eigenvectors of `H`. -/
noncomputable abbrev positivePart (cut : Lattice N) (U : GaugeField N) : FieldOp N := projector (frame adjointHom U cut).H
lemma sea_ad (cut : Lattice N) (W : Bkg N) : sea adE W cut=positivePart cut (fun e => ofE (W e)) := rfl
lemma around {K : Type*} [Group K] (V : RLink N K) (x : Lattice N) (i j) : YM.Lattice.travel V x (YM.Lattice.square i j)=
    V (x,i)*V (x+unitStep i,j)*(V (x,j)*V (x+unitStep j,i))⁻¹ := by
  simp only [YM.Lattice.square,YM.Lattice.travel,YM.Lattice.Step.pos_read,YM.Lattice.Step.vec_pos,
    YM.Lattice.Step.neg_read,YM.Lattice.Step.vec_neg,mul_one]
  rw [show x+YM.Lattice.step i+YM.Lattice.step j-YM.Lattice.step i=x+YM.Lattice.step j by abel,
    show x+YM.Lattice.step i+YM.Lattice.step j+-YM.Lattice.step i-YM.Lattice.step j=x by abel]
  simp only [_root_.mul_inv_rev,mul_assoc]; rfl
lemma around_to (U : GaugeField N) (x : Lattice N) (i j) :
    YM.Lattice.travel (fun e => toE (U e)) x (YM.Lattice.square i j)=toE (plaquette U x i j) := by
  rw [around]; simp only [plaquette,map_mul,map_inv]
lemma around_of (W : Bkg N) (x : Lattice N) (i j) :
    ofE (YM.Lattice.travel W x (YM.Lattice.square i j))=plaquette (fun e => ofE (W e)) x i j := by
  rw [around]; simp only [plaquette,map_mul,map_inv]
lemma guard_of {e : ℝ} (he : 0<e) (U : GaugeField N) (hU : ∀ x i j, i ≠ j → ‖(plaquette U x i j).val-1‖ ≤ e/2) :
    Guard (fun a => toE (U a)) e := by
  constructor
  · intro x i j hij; rw [around_to]
    exact (hU x i j hij).trans (by linarith)
  · intro x i j hij; rw [around_to]
    have a := hU x i j hij
    have b := matter_near (toE (plaquette U x i j))
    change _ ≤ 2*‖(plaquette U x i j).val-1‖ at b
    exact b.trans (by linarith)
lemma guard_one {e : ℝ} (he : 0<e) : Guard (fun _ => 1 : Bkg N) e := by
  have h : ∀ x i j, YM.Lattice.travel (fun _ => 1 : Bkg N) x (YM.Lattice.square i j)=1 := by
    intro x i j; rw [around]; simp
  constructor <;> intro x i j hij <;> rw [h,map_one] <;> simp [he.le]
lemma adjoint_bound (W : Bkg N) (h : PlaqBound firstF W (1/120)) : PlaqBound adE W (1/60) := fun x i j hij => by
  have a := h x i j hij
  have b := adjoint_near (ofE (YM.Lattice.travel W x (YM.Lattice.square i j)))
  change _ ≤ 2*‖fund _-1‖ at b
  change ‖fund _-1‖ ≤ _ at a
  exact b.trans (by linarith)
lemma regular_of (W : Bkg N) (h : PlaqBound adE W (1/60)) : Regular (fun e => ofE (W e)) := fun x i j hij => by
  rw [← around_of]; exact h x i j hij
/-- The index in terms of the rank of the projector on the positive eigenvectors of `H`. -/
lemma index_rank (cut : Lattice N) (U : GaugeField N) (h : Regular U) :
    latticeIndex cut U=(1/2)*trace (onSpin (N:=N) gammaFive)+(1/2)*trace (1 : FieldOp N)-((positivePart cut U).rank:ℂ) := by
  have s := band adjointHom U cut (plaq_regular U h)
  rw [← trace_rank s.projection.isIdempotentElem]
  have d : onSpin (N:=N) gammaFive*onSpin gammaFive=1 := by rw [spin_mul,five_sq,spin_one]
  have e : chiralGenerator cut U=(1/2:ℂ) • onSpin gammaFive+(1/2:ℂ) • (1 : FieldOp N)-projector (frame adjointHom U cut).H := by
    unfold chiralGenerator projector
    rw [overlap,polarity_is s,hermitian_is,mul_sub,mul_one,mul_smul_comm,mul_add,mul_one,← mul_assoc,d,one_mul]
    ext p q
    simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Complex.real_smul]
    push_cast; ring
  unfold latticeIndex
  rw [e,trace_sub,trace_add,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul]
lemma index_free (cut : Lattice N) : latticeIndex cut (trivialField N)=0 := by
  have g := (step02 cut (trivialField N) trivial_regular).2.2.2.1
  have u : IsUnit (overlap cut (trivialField N)).det := isUnit_iff_ne_zero.mpr (free_det cut)
  have a := congrArg (fun X => trace ((overlap cut (trivialField N))⁻¹*X)) g
  simp only [Matrix.mul_add,trace_add,two_smul] at a
  have b : (overlap cut (trivialField N))⁻¹*(overlap cut (trivialField N)*onSpin gammaFive*overlap cut (trivialField N))=
      onSpin gammaFive*overlap cut (trivialField N) := by
    rw [mul_assoc,← mul_assoc,Matrix.nonsing_inv_mul _ u,one_mul]
  have c : (overlap cut (trivialField N))⁻¹*(overlap cut (trivialField N)*onSpin gammaFive)=onSpin gammaFive := by
    rw [← mul_assoc,Matrix.nonsing_inv_mul _ u,one_mul]
  have d : trace ((overlap cut (trivialField N))⁻¹*(onSpin gammaFive*overlap cut (trivialField N)))=trace (onSpin (N:=N) gammaFive) := by
    rw [trace_mul_comm,mul_assoc,Matrix.mul_nonsing_inv _ u,mul_one]
  rw [b,c,d] at a
  unfold latticeIndex chiralGenerator
  rw [mul_sub,mul_one,trace_sub]
  linear_combination (1/2:ℂ)*a
/-- For admissible gauge fields the lattice index is a multiple of four. -/
theorem index_multiple : ∃ B₀ : ℕ, ∀ B : ℕ+, B₀ ≤ B → ∃ ε > (0:ℝ), ∀ (M : ℕ+) (cut : Lattice (M*2*B)) (U : GaugeField (M*2*B*2)),
    (∀ x i j, i ≠ j → ‖(plaquette U x i j).val-1‖ ≤ ε) →
      Regular (fermionLinks U) ∧ ∃ k : ℤ, latticeIndex cut (fermionLinks U)=4*k := by
  obtain ⟨o,H⟩ := ample_exists
  refine ⟨o,fun B hB => ?_⟩
  obtain ⟨e,he,A⟩ := H B hB
  refine ⟨e/2,half_pos he,fun M cut U hU => ?_⟩
  have b := A e he.le le_rfl
  have g := guard_of he U hU
  have g₀ : Guard (fun _ => 1 : Bkg (Domain M B)) e := guard_one he
  have m := index_mod_four b _ _ g g₀ cut
  have q : ∀ W : Bkg (Domain M B), Guard W e → PlaqBound matter (links W) (1/60) ∧ PlaqBound firstF (links W) (1/120) := fun W h => by
    have := h.children b.1
    exact ⟨(this.shrink (by linarith [b.2.1])).2,(this.shrink (by linarith [b.2.1])).1⟩
  have f := q _ g
  have f₀ := q _ g₀
  have ad := adjoint_bound _ f.2
  have ad₀ := adjoint_bound _ f₀.2
  have r := regular_of _ ad
  rw [rank_adjoint _ cut f.1 ad,rank_adjoint _ cut f₀.1 ad₀,sea_ad,sea_ad,links_is U] at m
  rw [links_is U] at r
  have tr : (fun e => ofE (links (fun _ => 1 : Bkg (Domain M B)) e))=trivialField (M*2*B) := by
    funext ⟨x,i⟩; change ofE (1*1)=1; rw [mul_one,map_one]
  rw [tr] at m
  have i := index_rank cut (fermionLinks U) r
  have i₀ := index_rank cut (trivialField (M*2*B)) trivial_regular
  rw [index_free] at i₀
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd.mp m)
  refine ⟨r,k,?_⟩
  have hk : ((positivePart cut (trivialField (M*2*B))).rank:ℂ)-(positivePart cut (fermionLinks U)).rank=4*k := by exact_mod_cast hk
  linear_combination i-i₀+hk
end
end Paper
