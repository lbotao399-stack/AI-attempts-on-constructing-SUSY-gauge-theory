import ActualEvenLogPear
import ActualEvenContourHues
import ActualEvenFee
set_option autoImplicit false
noncomputable section
namespace YM.CF.Vow.EvenSource
open Function Finset Filter MeasureTheory Lattice RG Skye Scree Vow Bake Rue
open Push.AbsoluteSums Trees Ursell Push.AbsoluteSums.Graph Gas
open scoped BigOperators Classical
variable {n:Side}{P:BudgetPoint}{h delta r:ℝ}{X:Support (More n)}
variable {I:Type*}[DecidableEq I]
variable {F G:I→Copy n}{A:I→ℝ}
-- All factors genuinely belong to one inflated actual root budget.
lemma evenProdDifference (U:Finset I)(hh:0≤h)
    (hf:∀ i∈U,EvenMedal P X ∅ (F i) h (r*A i))
    (hg:∀ i∈U,EvenMedal P X ∅ (G i) h (r*A i))
    (hd:∀ i∈U,EvenMedal P X ∅ (F i-G i) h (delta*r*A i)):
    EvenMedal P X ∅ ((∏ i∈U,F i)-(∏ i∈U,G i)) h
      ((U.card:ℝ)*delta*r^U.card*(∏ i∈U,A i)):=by
  induction U using Finset.induction_on with
  | empty=>simpa using (EvenMedal.zeroT (P:=P) (X:=X) (D:=∅) (h:=h))
  | insert i U hi ih=>
    have hf' j hj:=hf j (mem_insert_of_mem hj)
    have hg' j hj:=hg j (mem_insert_of_mem hj)
    have hd' j hj:=hd j (mem_insert_of_mem hj)
    have p:=ih hf' hg' hd'
    have q:=EvenMedal.prodP U G (fun i=>r*A i) hg' hh
    rw [Finset.prod_mul_distrib,Finset.prod_const] at q
    rw [prod_insert hi,prod_insert hi,prod_insert hi,card_insert_of_notMem hi]
    have read:=((hf i (mem_insert_self ..)).cross p hh).plus ((hd i (mem_insert_self ..)).cross q hh)
    convert read using 1 <;> push_cast <;> ring

-- The actual constants are 3/5 and delta=s.  Each cluster has k+1 factors.
lemma threeFifthPower (n:ℕ): (n:ℝ)*(3/5:ℝ)^n ≤ 1:=by
  cases n with
  | zero=>norm_num
  | succ n=> cases n with
    | zero=>norm_num
    | succ n=> induction n with
      | zero=>norm_num
      | succ n ih=>
        have a: (n:ℝ)+3≤((n:ℝ)+2)*(3/2:ℝ):=by nlinarith [Nat.cast_nonneg (α:=ℝ) n]
        have p:0≤(3/5:ℝ)^(n+2):=by positivity
        have b:=mul_le_mul_of_nonneg_right a p
        change ((n+3:ℕ):ℝ)*(3/5:ℝ)^(n+3)≤1
        rw [show n+3=(n+2)+1 by omega,pow_succ]
        push_cast
        have ih':((n:ℝ)+2)*(3/5:ℝ)^(n+2)≤1:=by exact_mod_cast ih
        nlinarith [mul_le_mul_of_nonneg_right b (show (0:ℝ)≤3/5 by norm_num)]

variable {F0 G0:Pax n}{T:Aura n→ℝ}{s:ℝ}{Y:Aura n}
variable (hh:1≤h)(hs:0≤s)
variable (hf:∀ i, EvenMedal P i.val ∅ (F0 i) h ((3/5)*T i))
variable (hg:∀ i, EvenMedal P i.val ∅ (G0 i) h ((3/5)*T i))
variable (hd:∀ i, EvenMedal P i.val ∅ (F0 i-G0 i) h (s*(3/5)*T i))
include hh hs hf hg hd
lemma staDifferenceEven (m:ℕ)(C:Clusters (Aura n)):
    EvenMedal P Y.val ∅ (sta F0 Y m C -sta G0 Y m C) h (s*sepV T Y m C):=by
  unfold sta sepV
  split_ifs with guard
  · have e:∀ j,(C.2 j).val⊆Y.val:=fun j=>guard.1.symm ▸ rimY C j
    let lift (i:Aura n)(j:(i.val⊆Y.val)) (H:Copy n)(price:ℝ)
        (u:EvenMedal P i.val ∅ H h price):EvenMedal P Y.val ∅ H h price:=
      u.stretchB j (Subset.refl _) (by simpa only [sdiff_empty] using j)
    have hp:= evenProdDifference (P:=P) (X:=Y.val) (r:=3/5) (delta:=s)
      (F:=fun j=>F0 (C.2 j)) (G:=fun j=>G0 (C.2 j)) (A:=fun j=>T (C.2 j))
      univ (zero_le_one.trans hh)
      (fun j _=>lift _ (e j) _ _ (hf _))
      (fun j _=>lift _ (e j) _ _ (hg _))
      (fun j _=>lift _ (e j) _ _ (hd _))
    have hT i:0≤T i:=by
      have h:0≤(3/5:ℝ)*T i:=(hf i).wage (zero_le_one.trans hh)
      linarith
    have hmul:=mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (threeFifthPower (Fintype.card (Option (Fin C.1)))) hs)
      (prod_nonneg fun j _=>hT (C.2 j))
    have hp':EvenMedal P Y.val ∅ _ h (s*∏ j,T (C.2 j)):=hp.big
      (by simpa only [Finset.card_univ,one_mul,mul_assoc,mul_left_comm,mul_comm] using hmul)
    unfold guava Ursell.clusters
    rw [←smul_sub]
    refine (hp'.rum _).big ?_
    rw [norm_div,Real.norm_eq_abs,Real.norm_of_nonneg (by positivity)]
    exact le_of_eq (by ring)
  · rw [sub_self,mul_zero]; exact EvenMedal.zeroT

variable {B:ℕ}{a gamma d q:ℝ}(t:Trees.Ready Palot.stern B T a gamma d q)(ha:0≤a)
include t ha
lemma spinDifferenceEven (m:ℕ):
    EvenMedal P Y.val ∅ (spinD P Y F0 m-spinD P Y G0 m) h (s*spanD Y T m):=by
  have hdom:=glomM (m:=m) Y t ha
  -- Full order k+1 price, not only one- and two-factor truncations.
  let p(k:ℕ):ℝ:=s*∑ j:Tuple (Aura n) k,sepV T Y m ⟨k,j⟩
  have sumP:Summable p:=by
    unfold p
    have h:=hdom.sigma
    simp_rw [tsum_fintype] at h
    exact h.mul_left s
  have coeff(k:ℕ): EvenMedal P Y.val ∅ (funge Y F0 m k-funge Y G0 m k) h (p k):=by
    unfold funge p; rw [←sum_sub_distrib,mul_sum]
    exact EvenMedal.sumP _ _ _ (fun j _=>staDifferenceEven hh hs hf hg hd m ⟨k,j⟩)
  have aF:∀ i,EvenMedal P i.val ∅ (F0 i) h (T i):=fun i=>(hf i).big
    (by have v:0≤(3/5:ℝ)*T i:=(hf i).wage (zero_le_one.trans hh); linarith)
  have aG:∀ i,EvenMedal P i.val ∅ (G0 i) h (T i):=fun i=>(hg i).big
    (by have v:0≤(3/5:ℝ)*T i:=(hg i).wage (zero_le_one.trans hh); linarith)
  have e: spinD P Y F0 m-spinD P Y G0 m=
      lasting P Y.val ∅ (fun k=>funge Y F0 m k-funge Y G0 m k):=by
    funext V; unfold spinD lasting zenS; split_ifs with v
    · exact ((raidEven Y V t hh aF ha m v).tsum_sub (raidEven Y V t hh aG ha m v)).symm
    · exact sub_self _
  rw [e]
  have h:=vautEven coeff sumP hh
  refine h.big ?_
  unfold p spanD
  rw [tsum_mul_left,hdom.tsum_sigma]
  simp_rw [tsum_fintype]
  exact le_rfl
end YM.CF.Vow.EvenSource
