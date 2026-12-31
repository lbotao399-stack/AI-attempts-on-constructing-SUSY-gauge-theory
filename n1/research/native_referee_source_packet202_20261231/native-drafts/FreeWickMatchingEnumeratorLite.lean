import FreeWickBlockLite

/-! Exact finite first-mate matching enumeration with the original
Wick recursion and original graded prefix sign. Products of pair
values are not inferred from a formal determinant identity. -/
namespace FreeWickMatchingEnumeratorLite
open scoped BigOperators
open FreeWickBlockLite
noncomputable section
variable {A:Type*}

structure PairRead (A:Type*) where
  left:A
  right:A
  between:List A

def pairValue (odd:A→Bool)(K:A→A→ℂ)(e:PairRead A):ℂ:=
  sign odd e.left e.between * K e.left e.right

def matchingValue (odd:A→Bool)(K:A→A→ℂ)(m:List(PairRead A)):ℂ:=
  (m.map(pairValue odd K)).prod

/-- All admissible complete pairings in the exact first-mate order.
This is an actual list enumeration (multiplicities preserved), not
an assumed abstract set of pairings. -/
def matchings (allowed:A→A→Bool) : ℕ→List A→List(List(PairRead A))
  | 0,l => if l.isEmpty then [[]] else []
  | _+1,[] => [[]]
  | n+1,a::l =>
    (List.ofFn fun i:Fin l.length=>
      if allowed a(l.get i) then
        (matchings allowed n(rest l i)).map fun m=>
          (⟨a,l.get i,l.take i.val⟩:PairRead A)::m
      else []).flatten

theorem wick_as_matching_sum (odd:A→Bool)(allowed:A→A→Bool)(K:A→A→ℂ)
    (n:ℕ)(l:List A):
    wickFuel odd allowed K n l=
      ((matchings allowed n l).map(matchingValue odd K)).sum:=by
  induction n generalizing l with
  | zero=>cases l<;>simp[wickFuel,matchings,matchingValue]
  | succ n ih=>
    cases l with
    | nil=>simp[wickFuel,matchings,matchingValue]
    | cons a l=>
      simp only[wickFuel,matchings,List.map_flatten,List.sum_flatten,List.map_ofFn,List.sum_ofFn]
      apply Finset.sum_congr rfl
      intro i _
      split
      · simp only[List.map_map,Function.comp_apply,matchingValue,List.map_cons,List.prod_cons,pairValue]
        rw[←List.sum_map_mul_left,ih]
        rfl
      · simp

/-- Enumerating after opening an arbitrary subset of legs. Each
retained leg is explicitly recorded; every consumed pair contributes
one literal signed coefficient, including zero-valued kernels. -/
structure PartialRead (A:Type*) where
  pairs:List(PairRead A)
  openLegs:List A

def partial (allowed:A→A→Bool):ℕ→List A→List(PartialRead A)
  | 0,l=>if l.isEmpty then [⟨[],[]⟩] else []
  | _+1,[]=>[⟨[],[]⟩]
  | n+1,a::l =>
    (partial allowed n l).map (fun T=>⟨T.pairs,a::T.openLegs⟩)++
      (List.ofFn fun i:Fin l.length=>
        if allowed a(l.get i) then
          (partial allowed n(rest l i)).map (fun T=>
            ⟨(⟨a,l.get i,l.take i.val⟩:PairRead A)::T.pairs,T.openLegs⟩)
        else []).flatten

/-- Any finite scalar functional of the retained list may be inserted
in the partial pairing expansion. The resulting recursion follows
directly, preserving every pair coefficient and order. -/
def partialValue (odd:A→Bool)(allowed:A→A→Bool)(K:A→A→ℂ) :
    ℕ→List A→(List A→ℂ)→ℂ
  | 0,l,f=>if l.isEmpty then f [] else 0
  | _+1,[],f=>f []
  | n+1,a::l,f=>
    partialValue odd allowed K n l(fun b=>f(a::b))+
      ∑ i:Fin l.length,
        if allowed a(l.get i) then
          pairValue odd K ⟨a,l.get i,l.take i.val⟩ *
            partialValue odd allowed K n(rest l i)f else 0

theorem partial_as_matching_sum (odd:A→Bool)(allowed:A→A→Bool)(K:A→A→ℂ)
    (n:ℕ)(l:List A)(f:List A→ℂ):
    partialValue odd allowed K n l f=
      ((partial allowed n l).map(fun T=>matchingValue odd K T.pairs*f T.openLegs)).sum:=by
  induction n generalizing l f with
  | zero=>cases l<;>simp[partialValue,partial,matchingValue]
  | succ n ih=>
    cases l with
    | nil=>simp[partialValue,partial,matchingValue]
    | cons a l=>
      simp only[partialValue,partial,List.map_append,List.sum_append,List.map_map,Function.comp_apply]
      rw[ih l (fun b=>f(a::b))]
      congr 1
      simp only[List.map_flatten,List.sum_flatten,List.map_ofFn,List.sum_ofFn]
      apply Finset.sum_congr rfl
      intro i _
      split
      · simp only[List.map_map,Function.comp_apply,matchingValue,List.map_cons,List.prod_cons,mul_assoc]
        rw[←List.sum_map_mul_left,ih]
        rfl
      · simp

#print axioms FreeWickMatchingEnumeratorLite.wick_as_matching_sum
#print axioms FreeWickMatchingEnumeratorLite.partial_as_matching_sum
end
end FreeWickMatchingEnumeratorLite

namespace FreeWickMatchingEnumeratorLite
open FreeWickBlockLite
variable {A : Type*}

/-- Uniform total coefficient cost of every partial matching. At each
stage there is one retain choice and at most N pair choices. The
absolute prefix sign is at most one; the estimate includes all
partial subsets, with no perturbative cancellation. -/
theorem partial_coeff_bound (odd : A → Bool) (allowed : A → A → Bool)
    (K : A → A → ℂ) (B : ℝ) (hB : 0 ≤ B) (N : ℕ)
    (n : ℕ) (l : List A) (hl : l.length ≤ N)
    (hK : ∀ a ∈ l, ∀ b ∈ l, ‖K a b‖ ≤ B) :
    ((partial allowed n l).map fun T => ‖matchingValue odd K T.pairs‖).sum ≤
      (1+N*B)^n := by
  have hpos : 1 ≤ 1+(N:ℝ)*B := by positivity
  induction n generalizing l with
  | zero =>
    cases l <;> simp [partial, matchingValue]
  | succ n ih =>
    cases l with
    | nil => simp [partial,matchingValue]
             exact one_le_pow₀ (by positivity) hpos
    | cons a l =>
      have hl' : l.length ≤ N := by simp at hl;omega
      have hret : ∀ a ∈ l, ∀ b ∈ l, ‖K a b‖ ≤ B :=
        fun a ha b hb => hK _ (List.mem_cons_of_mem _ ha) _ (List.mem_cons_of_mem _ hb)
      have hbret := ih l hl' hret
      have hbp (i : Fin l.length) :
          ((partial allowed n (rest l i)).map fun T=>‖matchingValue odd K T.pairs‖).sum ≤
            (1+N*B)^n :=
        ih _ ((Nat.le_of_lt (rest_short a l i)).trans hl)
          (fun x hx y hy => hret x (rest_mem hx) y (rest_mem hy))
      have pairBound(i:Fin l.length) :
        ‖pairValue odd K ⟨a,l.get i,l.take i.val⟩‖ ≤ B := by
        unfold pairValue sign
        rw[norm_mul]
        split <;> simp[norm_pow]
        all_goals exact hK a (List.mem_cons_self ..) _ (List.mem_cons_of_mem _ (List.get_mem ..))
      simp only[partial,List.map_append,List.sum_append,List.map_map,Function.comp_apply,
        List.map_flatten,List.sum_flatten,List.map_ofFn,List.sum_ofFn]
      have hpair:
        (∑ i : Fin l.length,
          ((if allowed a (l.get i) then
            (partial allowed n (rest l i)).map (fun T =>
              (⟨(⟨a,l.get i,l.take i.val⟩:PairRead A)::T.pairs,T.openLegs⟩:PartialRead A))
            else []).map (fun T=>‖matchingValue odd K T.pairs‖)).sum) ≤
              l.length*(B*(1+N*B)^n) := by
        calc
          _≤∑ i:Fin l.length,B*(1+N*B)^n:=by
            apply Finset.sum_le_sum
            intro i _
            split
            · simp only[List.map_map,Function.comp_apply,matchingValue,List.map_cons,List.prod_cons,norm_mul]
              rw[←List.sum_map_mul_left]
              exact mul_le_mul(pairBound i)(hbp i)
                (List.sum_nonneg fun x hx=>by obtain⟨T,hT,rfl⟩:=List.mem_map.mp hx;positivity) hB
            · simp;positivity
          _=_:=by simp
      calc
        _≤(1+N*B)^n+l.length*(B*(1+N*B)^n):=add_le_add hbret hpair
        _≤(1+N*B)^n+(N:ℝ)*(B*(1+N*B)^n):=by gcongr;exact_mod_cast hl'
        _=_:=by rw[pow_succ];ring

#print axioms FreeWickMatchingEnumeratorLite.partial_coeff_bound
end FreeWickMatchingEnumeratorLite
