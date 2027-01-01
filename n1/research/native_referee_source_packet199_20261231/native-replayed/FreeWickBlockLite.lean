import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.Ring.Basic
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Exact finite normal-Wick block factorization and continuity in the pair
kernels. The upstream recursion is fuelled; compare it to the structural
recursion once the fuel is at least the letter count. This is the actual
mechanism for the concrete free reference spatial cluster property, not a
postulated Fock-space vacuum uniqueness. -/
namespace FreeWickBlockLite
open Filter
open scoped Topology BigOperators
noncomputable section
variable {A:Type*}

def sign (odd:A→Bool) (a:A) (l:List A) : ℂ :=
  if odd a then (-1:ℂ)^((l.filter odd).length) else 1

def rest (l:List A) (i:Fin l.length) : List A :=
  l.take i.val ++ l.drop (i.val+1)

theorem rest_short (a:A) (l:List A) (i:Fin l.length) :
    (rest l i).length < (a::l).length := by
  simp [rest,List.length_take,List.length_drop]
  omega

theorem rest_mem {l:List A} {i:Fin l.length} {a:A} (ha:a∈rest l i) : a∈l := by
  rcases List.mem_append.mp ha with h|h
  · exact (List.take_sublist _ _).subset h
  · exact (List.drop_sublist _ _).subset h

/-- Actual normal-Wick recursion, preserving the pair-sign convention. -/
def wick (odd:A→Bool) (allowed:A→A→Bool) (K:A→A→ℂ) (l:List A) : ℂ :=
  match l with
  | [] => 1
  | a::l => ∑ i:Fin l.length,
      if allowed a (l.get i) then
        sign odd a (l.take i.val)*K a (l.get i)*wick odd allowed K (rest l i)
      else 0
termination_by l.length
decreasing_by exact rest_short _ _ _

/-- The original fuel recurrence (with the same actual list operations). -/
def wickFuel (odd:A→Bool) (allowed:A→A→Bool) (K:A→A→ℂ) : ℕ→List A→ℂ
  | 0,l=>if l.isEmpty then 1 else 0
  | n+1,[]=>1
  | n+1,a::l=>∑ i:Fin l.length,
      if allowed a (l.get i) then
        sign odd a (l.take i.val)*K a (l.get i)*wickFuel odd allowed K n (rest l i)
      else 0

theorem wickFuel_eq (odd:A→Bool) (allowed:A→A→Bool) (K:A→A→ℂ) (n:ℕ) (l:List A)
    (h:l.length≤n) : wickFuel odd allowed K n l=wick odd allowed K l := by
  induction n generalizing l with
  | zero =>
    have : l=[] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    subst l; simp [wickFuel,wick]
  | succ _ ih =>
    cases l with
    | nil => simp [wickFuel,wick]
    | cons a l =>
      rw [wickFuel,wick]
      refine Finset.sum_congr rfl fun i _=>?_
      split
      · rw [ih _ (by have:=rest_short a l i; omega)]
      · rfl

theorem wick_tendsto (odd:A→Bool) (allowed:A→A→Bool) (K:ℕ→A→A→ℂ) (L:A→A→ℂ)
    (h:∀ a b,Tendsto (fun n=>K n a b) atTop (𝓝 (L a b))) (l:List A) :
    Tendsto (fun n=>wick odd allowed (K n) l) atTop (𝓝 (wick odd allowed L l)) := by
  suffices key:∀ m:ℕ,∀ l:List A,l.length=m→
      Tendsto (fun n=>wick odd allowed (K n) l) atTop (𝓝 (wick odd allowed L l)) from
    key l.length l rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro l hl
    cases l with
    | nil => simpa [wick] using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(1:ℂ)) atTop (𝓝 1))
    | cons a l =>
      simp only [wick]
      apply tendsto_finsetSum
      intro i _
      by_cases e : allowed a (l.get i)
      · simp only [e,if_true]
        exact ((h a (l.get i)).const_mul _).mul
          (ih _ (by have:=rest_short a l i; omega) _ rfl)
      · simp only [e,if_false]
        exact tendsto_const_nhds

theorem wick_congr_on_list (odd:A→Bool) (allowed:A→A→Bool) (K L:A→A→ℂ) (l:List A)
    (h:∀ a∈l,∀ b∈l,K a b=L a b) : wick odd allowed K l=wick odd allowed L l := by
  suffices key:∀ n:ℕ,∀ l:List A,l.length=n→(∀ a∈l,∀ b∈l,K a b=L a b)→
      wick odd allowed K l=wick odd allowed L l from key l.length l rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro l hl he
    cases l with
    | nil=>simp [wick]
    | cons a l =>
      simp only [wick]
      apply Finset.sum_congr rfl
      intro i _
      split
      · rw [he a (List.mem_cons_self ..) (l.get i) (List.mem_cons_of_mem _ (List.get_mem _ _))]
        have e : ∀ b∈rest l i,∀ c∈rest l i,K b c=L b c :=
          fun b hb c hc=>he b (List.mem_cons_of_mem _ (rest_mem hb)) c (List.mem_cons_of_mem _ (rest_mem hc))
        rw [ih _ (by have:=rest_short a l i; omega) _ rfl e]
      · rfl

/-- Exactly block-diagonal pair kernels make Wick recursion multiplicative.
No cross-contraction signs are dropped: terms with a cross pair vanish
before taking signs, and internal mate passes never traverse the second
block. -/
theorem wick_append (odd:A→Bool) (allowed:A→A→Bool) (K:A→A→ℂ)
    (xs ys:List A) (hcross:∀ a∈xs,∀ b∈ys,K a b=0) :
    wick odd allowed K (xs++ys)=wick odd allowed K xs*wick odd allowed K ys := by
  suffices key:∀ n:ℕ,∀ xs:List A,xs.length=n→(∀ a∈xs,∀ b∈ys,K a b=0)→
      wick odd allowed K (xs++ys)=wick odd allowed K xs*wick odd allowed K ys from
    key xs.length xs rfl hcross
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro xs hxs hxy
    cases xs with
    | nil => simp [wick]
    | cons a l =>
      simp only [List.cons_append,wick]
      let e : Fin (l++ys).length ≃ Fin (l.length+ys.length) := finCongr (by simp)
      let li : Fin l.length→Fin (l++ys).length := fun i=>e.symm (i.castAdd ys.length)
      let ri : Fin ys.length→Fin (l++ys).length := fun i=>e.symm (i.natAdd l.length)
      have liv (i:Fin l.length):(li i).val=i.val := rfl
      have riv (i:Fin ys.length):(ri i).val=l.length+i.val := rfl
      let g : Fin (l++ys).length→ℂ := fun i=>
        if allowed a ((l++ys).get i) then
          sign odd a ((l++ys).take i.val)*K a ((l++ys).get i)*
            wick odd allowed K (rest (l++ys) i) else 0
      have split : (∑ i,g i)=(∑ i:Fin l.length,g (li i))+(∑ i:Fin ys.length,g (ri i)) := by
        calc
          _=∑ i:Fin (l.length+ys.length),g (e.symm i):=
            Fintype.sum_equiv e _ _ (fun i=>by simp)
          _=_:=by rw [Fin.sum_univ_add]
      have left (i:Fin l.length) :
          g (li i) =
          (if allowed a (l.get i) then sign odd a (l.take i.val)*K a (l.get i)*
              wick odd allowed K (rest l i) else 0)*wick odd allowed K ys := by
        have hget : (l++ys).get (li i)=l.get i := by
          simp only [List.get_eq_getElem,liv]
          exact List.getElem_append_left i.isLt
        have htake : (l++ys).take i.val=l.take i.val := List.take_append_of_le_length i.isLt.le
        have hrest : rest (l++ys) (li i)=rest l i++ys := by
          unfold rest
          simp only [liv,htake,List.drop_append_of_le_length (Nat.succ_le_of_lt i.isLt),List.append_assoc]
        have hc : ∀ b∈rest l i,∀ c∈ys,K b c=0 := fun b hb c hc=>hxy b (List.mem_cons_of_mem _ (rest_mem hb)) c hc
        have hi := ih (rest l i).length (by have:=rest_short a l i; omega) (rest l i) rfl hc
        simp only [g,liv,hget,htake,hrest,hi]
        by_cases h:allowed a (l.get i)=true <;> simp [h,mul_assoc]
      have right (i:Fin ys.length) : g (ri i)=0 := by
        have ee : (l++ys).get (ri i)=ys.get i := by
          simp only [List.get_eq_getElem,riv]
          rw [List.getElem_append_right (by omega)]
          congr 1
          omega
        simp only [g,ee,hxy a (List.mem_cons_self ..) (ys.get i) (List.get_mem _ _),mul_zero,zero_mul]
        split <;> rfl
      change (∑ i,g i)=_
      rw [split]
      simp only [left,right,Finset.sum_const_zero,add_zero,Finset.sum_mul]

theorem sign_norm (odd:A→Bool) (a:A) (l:List A) : ‖sign odd a l‖=1 := by
  unfold sign
  split <;> simp

/-- Fixed finite letter list with bounded eligible two-point kernels.
One extra power in the majorant avoids any combinatorial factorial
assumption. This is adequate for actual compact-word DCT. -/
theorem wick_uniform_bound (odd:A→Bool) (allowed:A→A→Bool) (K:A→A→ℂ)
    (L:ℕ) (M:ℝ) (hM:0≤M) (l:List A) (hlen:l.length≤L)
    (hb:∀ a∈l,∀ b∈l,allowed a b=true→‖K a b‖≤M) :
    ‖wick odd allowed K l‖≤(1+(L:ℝ)*M)^l.length := by
  let B:ℝ:=1+(L:ℝ)*M
  have hB:1≤B:=by
    dsimp [B]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hM)
  suffices key:∀ n:ℕ,∀ l:List A,l.length=n→l.length≤L→
      (∀ a∈l,∀ b∈l,allowed a b=true→‖K a b‖≤M)→‖wick odd allowed K l‖≤B^l.length from
    key l.length l rfl hlen hb
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro l hl hlen hb
    cases l with
    | nil=>simp [wick]
    | cons a l =>
      have hn:l.length+1=n:=by simpa only [List.length_cons] using hl
      have hL:l.length≤L:=(Nat.le_succ _).trans (by simpa only [List.length_cons] using hlen)
      rw [wick]
      have hj (i:Fin l.length) :
          ‖(if allowed a (l.get i) then
            sign odd a (l.take i.val)*K a (l.get i)*wick odd allowed K (rest l i)
            else 0:ℂ)‖≤M*B^l.length := by
        by_cases he:allowed a (l.get i)=true
        · simp only [he,if_true,norm_mul,sign_norm,one_mul]
          have hsmall:(rest l i).length≤l.length:=by
            have e:=rest_short a l i
            exact Nat.lt_succ_iff.mp e
          have hrec:(rest l i).length<n:=by
            rw [←hn]
            exact Nat.lt_succ_of_le hsmall
          have hbound:=ih (rest l i).length hrec (rest l i) rfl (hsmall.trans hL)
            (fun b hb' c hc' H=>hb b (List.mem_cons_of_mem _ (rest_mem hb'))
              c (List.mem_cons_of_mem _ (rest_mem hc')) H)
          have pp: B^(rest l i).length≤B^l.length :=
            pow_le_pow_right₀ hB hsmall
          exact mul_le_mul (hb a (List.mem_cons_self ..) (l.get i)
            (List.mem_cons_of_mem _ (List.get_mem _ _)) he) (hbound.trans pp)
            (norm_nonneg _) hM
        · simp only [List.get_eq_getElem] at he ⊢
          rw [if_neg he,norm_zero]
          exact mul_nonneg hM (pow_nonneg (le_trans zero_le_one hB) _)
      calc
        _≤∑ i:Fin l.length, ‖(if allowed a (l.get i) then
            sign odd a (l.take i.val)*K a (l.get i)*wick odd allowed K (rest l i)
            else 0:ℂ)‖ := norm_sum_le _ _
        _≤∑ _i:Fin l.length,M*B^l.length := Finset.sum_le_sum fun i _=>hj i
        _=(l.length:ℝ)*(M*B^l.length) := by simp
        _≤(L:ℝ)*(M*B^l.length) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hL
        _≤B^(a::l).length := by
          rw [List.length_cons,pow_succ]
          calc
            _=B^l.length*((L:ℝ)*M):=by ring
            _≤_:=mul_le_mul_of_nonneg_left (by dsimp [B]; linarith)
              (pow_nonneg (le_trans zero_le_one hB) _)

#print axioms FreeWickBlockLite.wickFuel_eq
#print axioms FreeWickBlockLite.wick_tendsto
#print axioms FreeWickBlockLite.wick_congr_on_list
#print axioms FreeWickBlockLite.wick_append
#print axioms FreeWickBlockLite.wick_uniform_bound
end
end FreeWickBlockLite
