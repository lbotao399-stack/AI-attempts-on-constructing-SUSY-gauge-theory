import MassIrreducible
import MassPrefix

/-! Multiplicity in the fourth-power determinant identity. A zero mode
costs two Gram factors per linear mass factor. Each positive nonunit
eigenvalue costs four per irreducible quadratic. -/
namespace Paper.Occupied
open Polynomial Finset
noncomputable section
variable {ι : Type*} [DecidableEq ι]

/-- Discard a block of equal minimal factors. A subset of maximal possible
remaining size bounds the old product, even when it met the discarded block. -/
private theorem packet_exchange (d : ι → ℝ) (h0 : ∀ i, 0 ≤ d i)
    {s b u : Finset ι} (hs : s ⊆ u) {a : ℝ} (ha : 0 ≤ a)
    (hb : ∀ i ∈ b, d i = a) (hm : ∀ i ∈ u, a ≤ d i) :
    ∃ t ⊆ u \ b, t.card = min s.card (u \ b).card ∧
      (∏ i ∈ s, d i) ≤ a ^ (s.card - t.card) * ∏ i ∈ t, d i := by
  let r := s \ b
  let z := u \ b
  have hr : r ⊆ z := fun i hi => mem_sdiff.mpr
    ⟨hs (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩
  have hl := card_le_card hr
  have he : r.card + (s ∩ b).card = s.card := card_sdiff_add_card_inter _ _
  obtain ⟨v,hv,hc⟩ := exists_subset_card_eq
    (min_le_right (s ∩ b).card (z \ r).card)
  rw [card_sdiff_of_subset hr] at hc
  have hd : Disjoint r v := disjoint_left.mpr fun i hi hj => (mem_sdiff.mp (hv hj)).2 hi
  refine ⟨r ∪ v,union_subset hr (hv.trans sdiff_subset),?_,?_⟩
  · rw [card_union_of_disjoint hd]
    change r.card + v.card = min s.card z.card
    omega
  have eq : s \ (s ∩ b) = r := by ext i; simp [r]
  have hp : (∏ i ∈ s ∩ b, d i) = a ^ (s ∩ b).card := by
    rw [prod_congr (rfl : s ∩ b = s ∩ b) (fun i hi => hb i (mem_inter.mp hi).2),
      prod_const]
  rw [← prod_sdiff (inter_subset_left (s₁:=s) (s₂:=b)),eq,hp,prod_union hd]
  have hc' : (s ∩ b).card = s.card - (r ∪ v).card + v.card := by
    rw [card_union_of_disjoint hd]
    omega
  rw [hc',pow_add,← mul_assoc, mul_comm (∏ i ∈ r, d i) (a ^ (s.card - _)),← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pow_nonneg ha _)
    (prod_nonneg fun i _ => h0 i))
  rw [← prod_const]
  exact prod_le_prod (fun _ _ => ha) fun i hi =>
    hm i (mem_sdiff.mp (mem_sdiff.mp (hv hi)).1).1

private def gramFactor (a : ℝ) : ℝ[X] := C a + C (1-a)*X^2

private theorem gramFactor_one (a : ℝ) : (gramFactor a).eval 1 = 1 := by
  simp [gramFactor]

private theorem gramFactor_ne (a : ℝ) : gramFactor a ≠ 0 := by
  intro h
  simpa [h] using gramFactor_one a

private theorem packet_zero {a : ℝ} (ha : 0 ≤ a) (h1 : a ≤ 1)
    {q : ℝ[X]} (hi : Irreducible q) (hq : q.eval 1 = 1) (hd : q ∣ gramFactor a) :
    q.eval 0 = a := by
  rcases mass_factor_eq ha h1 hi hd hq with e|e
  · have hz : q.eval 0 = 0 := by simp [e]
    exact hz.trans (by simpa [gramFactor] using
      (eval_eq_zero_of_dvd_of_eval_eq_zero hd hz).symm)
  · simp [e]

private theorem packet_factor {a : ℝ} (ha : 0 ≤ a) (h1 : a < 1) :
    ∃ (q : ℝ[X]) (e : ℕ), Irreducible q ∧ q.eval 1 = 1 ∧ q ∣ gramFactor a ∧
      0 < e ∧ e ≤ 2 ∧ q.natDegree ≤ e ∧ q^4 = gramFactor a ^ (2*e) := by
  have hnu : ¬IsUnit (gramFactor a) := by
    intro hu
    have he := eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hu)
    have hn := gramFactor_one a
    rw [he,eval_C,coeff_zero_eq_eval_zero] at hn
    exact h1.ne (by simpa [gramFactor] using hn)
  obtain ⟨p,hi,r,hr⟩ := WfDvdMonoid.exists_irreducible_factor hnu (gramFactor_ne a)
  have hv := gramFactor_one a
  rw [hr,eval_mul] at hv
  have hp := left_ne_zero_of_mul (ne_zero_of_eq_one hv)
  let q := p * C (p.eval 1)⁻¹
  have hq : Irreducible q :=
    (irreducible_mul_isUnit (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hp)))).mpr hi
  have hq1 : q.eval 1 = 1 := by simp [q,hp]
  have hd : q ∣ gramFactor a := by
    refine ⟨C (p.eval 1) * r,?_⟩
    unfold q
    rw [mul_assoc,← mul_assoc (C _),← map_mul,inv_mul_cancel₀ hp,map_one,one_mul,hr]
  rcases mass_factor_eq ha h1.le hq hd hq1 with e|e
  · have ha0 : a = 0 := by rw [← packet_zero ha h1.le hq hq1 hd,e,eval_X]
    refine ⟨q,1,hq,hq1,hd,by decide,by decide,by simp [e],?_⟩
    simp [e,ha0,gramFactor,← pow_mul]
  · refine ⟨q,2,hq,hq1,hd,by decide,by decide,?_,?_⟩
    · rw [e]
      exact natDegree_add_le_of_degree_le (by simp) (natDegree_C_mul_X_pow_le _ 2)
    · rw [e]; rfl

private theorem packet_remove (d : ι → ℝ) (h0 : ∀ i, 0 ≤ d i) (h1 : ∀ i, d i ≤ 1)
    {a : ℝ} {q : ℝ[X]} (hi : Irreducible q) (hq : q.eval 1 = 1) (hz : q.eval 0 = a)
    (hd : q ∣ gramFactor a) (u : Finset ι) (t : ℕ)
    (ht : gramFactor a ^ t ∣ ∏ i ∈ u, gramFactor (d i)) :
    ∃ b ⊆ u, b.card = t ∧ ∀ i ∈ b, d i = a := by
  induction t generalizing u with
  | zero => exact ⟨∅,empty_subset _,card_empty,by simp⟩
  | succ t ih =>
    rw [pow_succ'] at ht
    have he := hd.trans ((dvd_mul_right _ _).trans ht)
    obtain ⟨j,hj,hj'⟩ := (hi.prime.dvd_finsetProd_iff _).mp he
    have hdj := (packet_zero (h0 j) (h1 j) hi hq hj').symm.trans hz
    rw [← mul_prod_erase u (fun i => gramFactor (d i)) hj,hdj] at ht
    obtain ⟨b,hb,hc,hh⟩ := ih (u.erase j) ((mul_dvd_mul_iff_left (gramFactor_ne a)).mp ht)
    have hn : j ∉ b := fun h => notMem_erase _ _ (hb h)
    refine ⟨insert j b,insert_subset hj (hb.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem hn,hc],fun i h => ?_⟩
    rcases mem_insert.mp h with rfl|h
    · exact hdj
    · exact hh _ h

private theorem packet_prefix {q p : ℝ[X]} (h : ∀ j, 0 ≤ q.coeff j)
    (hp : ∀ j, 0 ≤ p.coeff j) (h1 : q.eval 1 = 1) {k e : ℕ}
    (he : q.natDegree ≤ e) (hk : e ≤ k) :
    massPrefix p (k-e) ≤ massPrefix (q*p) k := by
  have hsum : massPrefix q e = 1 := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le he)] at h1
    simpa only [massPrefix,one_pow,mul_one] using h1
  rw [massPrefix_mul,← one_mul (massPrefix p _),← hsum,massPrefix,sum_mul]
  refine (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (massPrefix_mono hp (Nat.sub_le_sub_left
      (Nat.le_of_lt_succ (mem_range.mp hi)) k)) (h i)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hk))
    fun i _ _ => mul_nonneg (h i) (massPrefix_nonneg hp _)

/-- Induction removes a full multiplicity at the bottom of the spectrum.
If fewer than a whole block are omitted, the last step pays for the
whole irreducible factor. No root selection or inverse determinant occurs. -/
private theorem packet_induction (d : ι → ℝ) (h0 : ∀ i, 0 ≤ d i) (h1 : ∀ i, d i ≤ 1)
    (u : Finset ι) (P : ℝ[X]) (hp : P.eval 1 = 1)
    (he : P^4 = ∏ i ∈ u, gramFactor (d i)) :
    (∀ j, 0 ≤ P.coeff j) ∧
    ∀ s ⊆ u, ∀ k : ℕ, u.card - s.card ≤ 2*k →
      (∏ i ∈ s, d i) ≤ (massPrefix P k * massPrefix P (k+1))^2 := by
  by_cases hall : ∀ i ∈ u, d i = 1
  · have hq : P^4 = 1 := by
      rw [he]
      exact prod_eq_one fun i hi => by simp [hall i hi,gramFactor]
    have hd := congrArg natDegree hq
    rw [natDegree_pow,natDegree_one] at hd
    have hc := eq_C_of_natDegree_eq_zero (show P.natDegree = 0 by omega)
    rw [hc,eval_C] at hp
    rw [hc,hp,map_one]
    constructor
    · intro j
      simp [coeff_one]
      split <;> simp
    · intro s hs k _
      rw [prod_eq_one (fun i hi => hall i (hs hi))]
      simp [massPrefix,coeff_one]
  push Not at hall
  obtain ⟨j,hj,hj'⟩ := hall
  obtain ⟨i,hi,hm⟩ := exists_min_image u d ⟨j,hj⟩
  have ha := (hm j hj).trans_lt (lt_of_le_of_ne (h1 j) hj')
  obtain ⟨q,e,hq,hq1,hqd,he0,he2,heq,hpow⟩ := packet_factor (h0 i) ha
  have hqp : q ∣ P := by
    apply hq.prime.dvd_of_dvd_pow (n := 4)
    rw [he]
    exact hqd.trans (dvd_prod_of_mem (fun l => gramFactor (d l)) hi)
  obtain ⟨R,hR⟩ := hqp
  have hr1 := hp
  rw [hR,eval_mul,hq1,one_mul] at hr1
  rw [hR,mul_pow,hpow] at he
  obtain ⟨b,hb,hc,hval⟩ := packet_remove d h0 h1 hq hq1
    (packet_zero (h0 i) (h1 i) hq hq1 hqd) hqd u (2*e) ⟨R^4,he.symm⟩
  have hbe : (∏ l ∈ b, gramFactor (d l)) = gramFactor (d i) ^ (2*e) := by
    rw [prod_congr (rfl : b = b) (fun l hl => congrArg gramFactor (hval l hl)),prod_const,hc]
  have hr : R^4 = ∏ l ∈ u \ b, gramFactor (d l) := by
    rw [← prod_sdiff hb,hbe,mul_comm _ (gramFactor _ ^ _)] at he
    exact mul_left_cancel₀ (pow_ne_zero _ (gramFactor_ne _)) he
  have hlt : (u \ b).card < u.card := by
    have h := card_le_card hb
    rw [card_sdiff_of_subset hb]
    omega
  obtain ⟨hrp,hind⟩ := packet_induction d h0 h1 (u \ b) R hr1 hr
  have hqpos := mass_factor (h0 i) (h1 i) hq hqd hq1
  have hpp (l : ℕ) : 0 ≤ P.coeff l := by
    rw [hR,coeff_mul]
    exact sum_nonneg fun _ _ => mul_nonneg (hqpos _) (hrp _)
  refine ⟨hpp,fun s hs k hk => ?_⟩
  have hupp (n : ℕ) : 0 ≤ massPrefix P n := massPrefix_nonneg hpp n
  have hconst {f : ℝ[X]} (hf : ∀ j, 0 ≤ f.coeff j) (n : ℕ) :
      f.coeff 0 ≤ massPrefix f n :=
    single_le_sum (f := f.coeff) (fun j _ => hf j) (mem_range.mpr (Nat.succ_pos n))
  by_cases hu : s = u
  · subst s
    have hz := congrArg (eval 0) (show P^4 = ∏ i ∈ u, gramFactor (d i) by
      rw [hR,mul_pow,hpow,he])
    simp only [eval_pow,eval_prod,gramFactor,eval_add,eval_C,eval_mul,eval_X,
      zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at hz
    rw [← hz,← coeff_zero_eq_eval_zero,show (4:ℕ) = 2*2 by decide,pow_mul]
    apply pow_le_pow_left₀ (sq_nonneg _)
    rw [sq]
    exact mul_le_mul (hconst hpp k) (hconst hpp _) (hpp _) (hupp _)
  have hcard := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs,hu⟩)
  obtain ⟨t,ht,htc,hle⟩ := packet_exchange d h0 hs (h0 i) hval hm
  have htn := prod_nonneg (s:=t) (f:=d) fun j _ => h0 j
  have hpfx (l : ℕ) (hl : e ≤ l) : massPrefix R (l-e) ≤ massPrefix P l := by
    rw [hR]
    exact packet_prefix hqpos hrp hq1 heq hl
  rw [card_sdiff_of_subset hb] at htc
  by_cases he' : e ≤ k
  · have hle' := hle.trans (mul_le_of_le_one_left htn
      (pow_le_one₀ (h0 i) (h1 i)))
    refine hle'.trans ((hind t ht (k-e) ?_).trans ?_)
    · rw [card_sdiff_of_subset hb]
      omega
    · refine pow_le_pow_left₀ (mul_nonneg (massPrefix_nonneg hrp _)
        (massPrefix_nonneg hrp _)) ?_ _
      rw [show k-e+1 = k+1-e by omega]
      exact mul_le_mul (hpfx k he') (hpfx _ (by omega)) (massPrefix_nonneg hrp _) (hupp _)
  have hk1 : k = 1 := by omega
  have he'2 : e = 2 := by omega
  subst k
  have ht' : t = u \ b := eq_of_subset_of_card_le ht (by
    rw [card_sdiff_of_subset hb]
    omega)
  have hrem : (∏ j ∈ t, d j) = (R.coeff 0)^4 := by
    have hz := congrArg (eval 0) hr
    simp only [eval_pow,eval_prod,gramFactor,eval_add,eval_C,eval_mul,eval_X,
      zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at hz
    rw [ht',← hz,coeff_zero_eq_eval_zero]
  have hconst1 : d i * R.coeff 0 ≤ massPrefix P 1 := by
    refine le_trans (le_of_eq ?_) (hconst hpp _)
    rw [hR,coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero,eval_mul,packet_zero (h0 i) (h1 i) hq hq1 hqd]
  have hconst2 := (hconst hrp _).trans (hpfx (1+1) (by omega))
  have hub := card_le_card hb
  have hpow2 := pow_le_pow_of_le_one (h0 i) (h1 i)
    (show 2 ≤ s.card - t.card by omega)
  refine (hle.trans (mul_le_mul_of_nonneg_right hpow2 htn)).trans ?_
  rw [hrem,show d i ^ 2 * R.coeff 0 ^ 4 = (d i * R.coeff 0 * R.coeff 0)^2 by ring]
  exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg (h0 i) (hrp _)) (hrp _))
    (mul_le_mul hconst1 hconst2 (hrp _) (hupp _)) _
termination_by u.card

theorem subset_gram_geometric {P : Polynomial ℝ} [Fintype ι] (d : ι → ℝ)
    (h0 : ∀ i, 0 ≤ d i) (h1 : ∀ i, d i ≤ 1) (hp : P.eval 1 = 1)
    (he : P^4 = ∏ i, (C (d i) + C (1-d i)*X^2))
    (s : Finset ι) {k : ℕ} (hk : Fintype.card ι - s.card ≤ 2*k) :
    (∏ i ∈ s, d i) ≤ (massPrefix P k * massPrefix P (k+1))^2 :=
  (packet_induction d h0 h1 univ P hp he).2 s (subset_univ _) k hk

theorem subset_gram_short {P : Polynomial ℝ} [Fintype ι] (d : ι → ℝ)
    (h0 : ∀ i, 0 ≤ d i) (h1 : ∀ i, d i ≤ 1) (hp : P.eval 1 = 1)
    (he : P^4 = ∏ i, (C (d i) + C (1-d i)*X^2))
    (s : Finset ι) {k : ℕ} (hk : Fintype.card ι - s.card + 2 ≤ 2*k) :
    (∏ i ∈ s, d i) ≤ (massPrefix P k)^4 := by
  have h := packet_induction d h0 h1 univ P hp he
  have hle := h.2 s (subset_univ _) (k-1) (by rw [card_univ]; omega)
  rw [show k - 1 + 1 = k by omega] at hle
  refine hle.trans ?_
  rw [show (4:ℕ) = 2*2 by decide,pow_mul]
  apply pow_le_pow_left₀ (mul_nonneg (massPrefix_nonneg h.1 _) (massPrefix_nonneg h.1 _))
  rw [sq]
  exact mul_le_mul_of_nonneg_right (massPrefix_mono h.1 (Nat.sub_le _ _)) (massPrefix_nonneg h.1 _)

end
end Paper.Occupied
