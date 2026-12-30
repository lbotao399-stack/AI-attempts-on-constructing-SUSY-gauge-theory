import YM.CF.Index.Rank
import YM.CF.Dial.Cheek

/-! # The rank of the block projector is constant modulo four

The blocking construction uses the projector `Dial.spar j M U`. Its rank depends on the
background `U` only through a multiple of four, uniformly in the odd block number `M`. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Index.Section
open Lattice Lat Cube SU Join
open Tulip (Male art love profile Chin Single shelf Lively)
open Fir (tub bar)
open scoped Matrix.Norms.L2Operator MatrixOrder Topology BigOperators Kronecker Matrix
attribute [local instance] opCStarAlgebra

/-- The gap of the improved kernel, with a smaller tolerance than in the construction. -/
lemma block_gap (j : ℕ) (hj : 1≤j) : ∃ r : ℝ, 0<r ∧ ∃ v : ℕ, ∀ (M : Male) (N : Side), v≤N.val →
    ∀ U : Bkg (More N), Guard U r → ‖art N j M.val (profile U)*art N j M.val (profile U)-1‖ ≤ 1/4 := by
  let f := fun (M : Male) N (x : Chin N) => art N j M.val x*art N j M.val x-1
  obtain ⟨a,r,e,h,hp,hh,v,L⟩ := ((Tulip.maleP j hj).prod (Tulip.maleP j hj)).sub Lively.one
  obtain ⟨d,m,p1,p2,-,-,w,H⟩ := Lively.estate (f:=f) L h hh hp (1/4) (by norm_num) (by
    intro i N _
    obtain ⟨he,hx⟩ := Tulip.art_one N hj i.val i.property
    unfold f; rw [he]
    simp only [mul_sub,sub_mul,mul_one,one_mul,Matrix.smul_mul,Matrix.mul_smul,hx.isIdempotentElem.eq]; module)
  refine ⟨m,p2,w,fun M N hv U hg => ?_⟩
  have e : ∀ z, z=profile U → ‖z-profile U‖<m := fun z h => by rw [h,sub_self,norm_zero]; exact p2
  exact (H M N hv).lib.boundOp p1.le ⟨_,⟨U,hg,e _ rfl⟩⟩

section Entries
variable {n : Type} [Fintype n] [DecidableEq n]
lemma entry_norm (i j : n) (c : ℂ) : ‖Matrix.single i j c‖ ≤ ‖c‖ := by
  have e : (Matrix.single i j c)ᴴ*Matrix.single i j c=Matrix.diagonal (Pi.single j (star c*c)) := by
    rw [Matrix.conjTranspose_single,Matrix.single_mul_single_same,Matrix.diagonal_single]
  have b := Matrix.l2_opNorm_conjTranspose_mul_self (Matrix.single i j c)
  rw [e,Matrix.l2_opNorm_diagonal,Pi.norm_single,norm_mul,norm_star] at b
  nlinarith [norm_nonneg c,norm_nonneg (Matrix.single i j c)]
lemma entries_norm (A : Op n) : ‖A‖ ≤ ∑ i, ∑ j, ‖A i j‖ := by
  nth_rw 1 [Matrix.matrix_eq_sum_single A]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => entry_norm i j _))
end Entries

/-- The first moment of the path kernel is bounded uniformly in the block number. -/
lemma block_moment (j : ℕ) (hj : 1≤j) : ∃ S : ℝ, 0≤S ∧ ∀ M : Male,
    (∀ a b, Summable fun z => ‖tub (bar j M.val) z a b‖) ∧ (Summable fun z => ‖tub (bar j M.val) z‖) ∧
    (Summable fun z => ‖tub (bar j M.val) z‖*(8*Laurent.size z)) ∧ ∑' z, ‖tub (bar j M.val) z‖*(8*Laurent.size z) ≤ S := by
  obtain ⟨⟨σ,C,hσ,hC,H⟩,-⟩ := Fir.tub_bill (Fir.barBudget j hj (fun M : Male => M.val) (fun M => M.property))
    (fun i p hp x hx => Fir.bar_overlap _ _ hp x hx)
  let K : ℝ := ∑ _a : SpinIdx, ∑ _b : SpinIdx, C
  have hK : 0≤K := by positivity
  refine ⟨8/σ*K,by positivity,fun M => ?_⟩
  have h (a b) := H M a b
  simp only [mul_one] at h
  have s0 (a b) : Summable fun z => ‖tub (bar j M.val) z a b‖ := ((h a b).unweighted hσ.le).2.1
  have hsum : Summable fun z => ∑ a, ∑ b, Real.exp (σ*Laurent.size z)*‖tub (bar j M.val) z a b‖ :=
    summable_sum fun a _ => summable_sum fun b _ => (h a b).2.1
  have ht : ∑' z, ∑ a, ∑ b, Real.exp (σ*Laurent.size z)*‖tub (bar j M.val) z a b‖ ≤ K := by
    rw [Summable.tsum_finsetSum fun a _ => summable_sum fun b _ => (h a b).2.1]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Summable.tsum_finsetSum fun b _ => (h a b).2.1]
    exact Finset.sum_le_sum fun b _ => (h a b).2.2
  have p (z) : ‖tub (bar j M.val) z‖*(8*Laurent.size z) ≤
      8/σ*∑ a, ∑ b, Real.exp (σ*Laurent.size z)*‖tub (bar j M.val) z a b‖ := by
    have e : 8*(Laurent.size z:ℝ) ≤ 8/σ*Real.exp (σ*Laurent.size z) := by
      have := Real.add_one_le_exp (σ*Laurent.size z)
      rw [div_mul_eq_mul_div,le_div_iff₀ hσ]; nlinarith
    calc _ ≤ (∑ a, ∑ b, ‖tub (bar j M.val) z a b‖)*(8/σ*Real.exp (σ*Laurent.size z)) :=
          mul_le_mul (entries_norm _) e (by positivity) (by positivity)
      _ = _ := by simp only [Finset.sum_mul,Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have s1 := (hsum.mul_left (8/σ)).of_nonneg_of_le (fun z => by positivity) p
  refine ⟨s0,?_,s1,?_⟩
  · exact (summable_sum fun a _ => summable_sum fun b _ => s0 a b).of_nonneg_of_le (fun z => norm_nonneg _) fun z => entries_norm _
  · exact (s1.tsum_le_tsum p (hsum.mul_left _)).trans (by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left ht (by positivity))

variable {N : Side}
lemma improved_art (j : ℕ) (hj : 1≤j) (M : Male) (U : Bkg (More N)) :
    love N (improved matter U (tub (bar j M.val)))=art N j M.val (profile U) := by
  obtain ⟨_,_,H⟩ := block_moment j hj
  have k := kern_matter U (tub (bar j M.val)) (H M).1 (H M).2.1
  unfold improved art Tulip.pale Tulip.reserveP
  rw [map_sub,map_add,map_star,map_one,Tulip.ice_pr]; simp only [k]
lemma travel_flat {s : Side} (w : Walk) (x : Site s) : travel (1 : Bkg s) x w=1 := by
  induction w generalizing x with
  | nil => simp [travel]
  | cons i w ih => simp [travel,Step.read,ih]
lemma improved_flat (U : Bkg (More N)) (f : Cover → Op SpinIdx) :
    improved (1 : E →* UNI Slot) U f=improved matter 1 f := by
  have e (o z) : layer (1 : E →* UNI Slot) U f o z=layer matter 1 f o z := by
    unfold layer; simp only [travel_flat,map_one]; rfl
  unfold improved kern; simp only [e]
lemma flat_sq (j : ℕ) (hj : 1≤j) (M : Male) (U : Bkg (More N)) :
    improved (1 : E →* UNI Slot) U (tub (bar j M.val))*improved (1 : E →* UNI Slot) U (tub (bar j M.val))=1 := by
  apply (love N).injective
  rw [improved_flat]
  change love N (_*_)=love N 1
  rw [show ∀ A B : Op (Model N), love N (A*B)=love N A*love N B from fun A B => map_mul _ A B,
    show love N (1 : Op (Model N))=1 from map_one _,improved_art j hj M,Tulip.profile_trivial]
  obtain ⟨he,hx⟩ := Tulip.art_one N hj M.val M.property
  rw [he]; simp only [mul_sub,sub_mul,mul_one,one_mul,Matrix.smul_mul,Matrix.mul_smul,hx.isIdempotentElem.eq]; module
lemma rank_love (A : Op (Model N)) : (love N A).rank=A.rank := Matrix.rank_reindex ..

/-- The case of one block, where the projector is the overlap projector. -/
lemma one_block {m B : Side} {e : ℝ} (b : Ample B e) (j : ℕ) {M : Male} (hM : M.val=1) (U : Bkg (Domain m B)) (h : Guard U e) :
    (Dial.spar (N:=CSide m B) j M U).rank=(sea matter (links U) (anticut (CSide m B))).rank := by
  have hs : Safe (frame matter (links U) (anticut (CSide m B))).H := band matter _ _ ((h.children b.1).shrink (by linarith [b.1,b.2.1])).2
  unfold Dial.spar Tulip.funde; rw [if_pos hM]
  rw [Tulip.dome_kernel,Tulip.oriented_love hs,rank_love]
/-- The rank identity for several blocks. -/
lemma many_blocks {m B : Side} (j : ℕ) (hj : 1≤j) {M : Male} (hM : M.val≠1) (U : Bkg (Domain m B)) {e d S : ℝ} (he : 0≤e) (h : Guard U e)
    (hc : enoughV B e d) (hd : 0≤d) (hS : ∑' z, ‖tub (bar j M.val) z‖*(8*Laurent.size z) ≤ S) (hb : 2*(S*d) ≤ 1/100000)
    (gap : ‖art (CSide m B) j M.val (profile U)*art (CSide m B) j M.val (profile U)-1‖ ≤ 1/4) :
    (Dial.spar (N:=CSide m B) j M U).rank+(projector (improved (N:=CSide m B) (1 : E →* UNI (Option Pair)) U (tub (bar j M.val)))).rank=
      4*(projector (improved (N:=CSide m B) firstF U (tub (bar j M.val)))).rank := by
  obtain ⟨_,_,L⟩ := block_moment j hj
  obtain ⟨v,hv,hs⟩ := section_exists m B he U h hc
  have g : ‖improved (N:=CSide m B) matter U (tub (bar j M.val))*improved (N:=CSide m B) matter U (tub (bar j M.val))-1‖ ≤ 1/4 := by
    rw [← Tulip.love_money,map_sub,map_mul,map_one,improved_art j hj M]; exact gap
  have hA := safe_of_sq (improved_self (N:=CSide m B) U (tub (bar j M.val)) matter) (g.trans (by norm_num))
  have r : (Dial.spar (N:=CSide m B) j M U).rank=(projector (improved (N:=CSide m B) matter U (tub (bar j M.val)))).rank := by
    unfold Dial.spar Tulip.funde; rw [if_neg hM]
    rw [← improved_art j hj M,Tulip.oriented_love hA,rank_love]
  rw [r]
  exact index_paths (N:=CSide m B) U _ hs hv (L M).2.1 (L M).2.2.1
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hS hd) zero_le_two).trans hb) g (flat_sq j hj M U)

/-- **The index of the blocking construction modulo four.** -/
theorem block_mod_four (j : ℕ) (hj : 1≤j) : ∃ d : ℝ, 0<d ∧ ∃ r : ℝ, 0<r ∧ ∃ v : ℕ, ∀ {m B : Side} {e : ℝ},
    0≤e → e≤r → v≤(CSide m B).val → enoughV B e d → ∀ (M : Male) (U V : Bkg (Domain m B)), Guard U e → Guard V e →
      (Dial.spar (N:=CSide m B) j M U).rank ≡ (Dial.spar (N:=CSide m B) j M V).rank [MOD 4] := by
  obtain ⟨S,hS,L⟩ := block_moment j hj
  obtain ⟨r,hr,v,gap⟩ := block_gap j hj
  have hp : 0<1/(200000*(S+1)) := by positivity
  have hs := half_pos slowness_pos
  refine ⟨min (1/(200000*(S+1))) (slowness/2),lt_min hp hs,min r (1/30720),lt_min hr (by norm_num),v,?_⟩
  intro m B e h0 he hv hc M U V hU hV
  have c1 : enoughV B e (1/(200000*(S+1))) := ⟨hc.1,hc.2.trans_le (min_le_left ..)⟩
  have b : Ample B e := ⟨h0,by have := he.trans (min_le_right ..); linarith,hc.1,hc.2.trans_le (min_le_right ..)⟩
  have hr' := he.trans (min_le_left ..)
  by_cases hM : M.val=1
  · rw [one_block b j hM U hU,one_block b j hM V hV]; exact index_mod_four b U V hU hV _
  have hb : 2*(S*(1/(200000*(S+1)))) ≤ 1/100000 := by
    rw [← mul_assoc,mul_one_div,div_le_iff₀ (by positivity)]; linarith
  have x := many_blocks j hj hM U h0 hU c1 hp.le (L M).2.2.2 hb (gap M _ hv U (hU.shrink hr'))
  have y := many_blocks j hj hM V h0 hV c1 hp.le (L M).2.2.2 hb (gap M _ hv V (hV.shrink hr'))
  rw [show improved (N:=CSide m B) (1 : E →* UNI (Option Pair)) U (tub (bar j M.val))=improved (N:=CSide m B) (1 : E →* UNI (Option Pair)) V (tub (bar j M.val)) from rfl] at x
  unfold Nat.ModEq; omega

/-- The tolerance of the construction, compared with the tolerance of the section used here. -/
def exchange : ℝ := min 1 (low/Cube.low)
lemma exchange_pos : 0<exchange := lt_min one_pos (div_pos low_p Cube.low_p)
lemma enough_exchange {B : Side} {e d : ℝ} (he : 0≤e) (h : Cube.enoughV B e (d*exchange)) (hd : 0<d) :
    Cube.pot B e*(168/Cube.low)<d*exchange ∧ (d ≤ 12 → enoughV B e d) := by
  have hc := Cube.low_p
  have hl := low_p
  have hw : 0≤1/(Cube.width B:ℝ) := by positivity
  have hp : 0≤Cube.pot B e := by unfold Cube.pot; positivity
  have h₂ := h.2
  have hf : 4/Cube.low*(14*(1/(Cube.width B:ℝ)+3*Cube.pot B e))=56/Cube.low*(1/(Cube.width B:ℝ))+Cube.pot B e*(168/Cube.low) := by ring
  rw [hf] at h₂
  have hq : 0≤56/Cube.low*(1/(Cube.width B:ℝ)) := by positivity
  have h₁ : Cube.pot B e*(168/Cube.low)<d*exchange := by linarith
  refine ⟨h₁,fun h12=>?_⟩
  have ht : d*exchange≤d*(low/Cube.low) := mul_le_mul_of_nonneg_left (min_le_right ..) hd.le
  have hz (x : ℝ) (hx : x/Cube.low<d*(low/Cube.low)) : x<d*low := by
    rw [← mul_div_assoc] at hx; exact (div_lt_div_iff_of_pos_right hc).mp hx
  constructor
  · have := hz (Cube.pot B e*168) (by rw [mul_div_assoc]; exact h₁.trans_le ht)
    change Cube.pot B e*7≤low/2
    nlinarith
  · have := hz (56*(1/(Cube.width B:ℝ))+Cube.pot B e*168) (by
      refine lt_of_eq_of_lt ?_ (h₂.trans_le ht); ring)
    change 4/low*(14*(1/(Cube.width B:ℝ)+3*Cube.pot B e))<d
    rw [div_mul_eq_mul_div,div_lt_iff₀ hl]; linarith
/-- The slowness of the unit section that the comparison needs. -/
def fine (j : ℕ) : ℝ := if h : 1≤j then min 12 (block_mod_four j h).choose*exchange else 1
lemma fine_pos (j : ℕ) : 0<fine j := by
  unfold fine; split_ifs with h
  · exact mul_pos (lt_min (by norm_num) (block_mod_four j h).choose_spec.1) exchange_pos
  · exact one_pos
lemma fine_spec (j : ℕ) (hj : 1≤j) : ∃ r : ℝ, 0<r ∧ ∃ v : ℕ, ∀ {m B : Side} {e : ℝ},
    0≤e → e≤r → v≤(CSide m B).val → Cube.enoughV B e (fine j) → ∀ (M : Male) (U V : Bkg (Domain m B)), Guard U e → Guard V e →
      (Dial.spar (N:=CSide m B) j M U).rank ≡ (Dial.spar (N:=CSide m B) j M V).rank [MOD 4] := by
  unfold fine; rw [dif_pos hj]
  obtain ⟨r,hr,v,H⟩ := (block_mod_four j hj).choose_spec.2
  refine ⟨r,hr,v,fun {m B e} h0 he hv hb => H h0 he hv ?_⟩
  have h := (enough_exchange h0 hb (lt_min (by norm_num) (block_mod_four j hj).choose_spec.1)).2 (min_le_left ..)
  exact ⟨h.1,h.2.trans_le (min_le_right ..)⟩
end YM.CF.Index.Section
