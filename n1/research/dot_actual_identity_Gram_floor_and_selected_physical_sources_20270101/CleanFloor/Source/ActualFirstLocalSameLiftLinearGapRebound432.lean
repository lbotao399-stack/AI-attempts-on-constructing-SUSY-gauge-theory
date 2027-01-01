import ActualFirstNativeLinearPathEditGapRebound432

/-! Actual existing padding/permutation path program with an explicit
swap-only certificate. At the fixed first scale a quadratic count
suffices: all swap prefixes have length at most the actual padded
path length. A local rectangle may therefore contain every genuine
swap root, instead of assuming a global curl bound. -/
noncomputable section
namespace XuGap.ActualNativePathEdit948
open ActualNativeSignedRootedPredictor851 ActualNativeAdditiveAxialCurl851
  ActualFiniteSU2OverlapU01
variable {n:ℕ}[NeZero n]

def actualEditOnlySwap432 {p q:List Step}:Edit p q→Prop
  | .swap _ _ _ _=>True
  | .cancel _ _ _=>False
  | .insert _ _ _=>False

def actualChainOnlySwaps432 {p q:List Step}:Chain p q→Prop
  | .nil _=>True
  | .cons e t=>actualEditOnlySwap432 e ∧ actualChainOnlySwaps432 t

theorem actualPrependEditOnlySwap432 (s:Step){p q:List Step}(e:Edit p q)
    (h:actualEditOnlySwap432 e):actualEditOnlySwap432 (prependEdit s e):=by
  cases e <;> exact h

theorem actualPrependChainOnlySwaps432 (s:Step){p q:List Step}(t:Chain p q)
    (h:actualChainOnlySwaps432 t):actualChainOnlySwaps432 (prependChain s t):=by
  induction t with
  | nil=>trivial
  | cons e t ih=>exact ⟨actualPrependEditOnlySwap432 s e h.1,ih h.2⟩

theorem actualChainTransOnlySwaps432 {p q r:List Step}(t:Chain p q)(u:Chain q r)
    (ht:actualChainOnlySwaps432 t)(hu:actualChainOnlySwaps432 u):
    actualChainOnlySwaps432 (chainTrans t u):=by
  induction t with
  | nil=>exact hu
  | cons e t ih=>exact ⟨ht.1,ih u ht.2 hu⟩

theorem actualBubbleOnlySwaps432 (s:Step)(a b:List Step):
    actualChainOnlySwaps432 (bubble s a b):=by
  induction a with
  | nil=>trivial
  | cons u a ih=>
    unfold bubble
    exact actualChainTransOnlySwaps432 _ _
      (actualPrependChainOnlySwaps432 u _ ih) ⟨trivial,trivial⟩

/-- Original perm_chain_count proof, strengthened by the true
swap-only program certificate. Same literal bubble order. -/
theorem actualPermChainOnlySwapsCount432 (p q:List Step)(h:p.Perm q):
    ∃ t:Chain p q,chainSwaps t≤p.length^2 ∧ actualChainOnlySwaps432 t:=by
  induction q generalizing p with
  | nil=>
    have he:p=[]:=List.length_eq_zero_iff.mp (by simpa using h.length_eq)
    subst p
    exact ⟨.nil [],by simp [chainSwaps],trivial⟩
  | cons s q ih=>
    have hm:s∈p:=h.mem_iff.mpr (by simp)
    obtain ⟨a,b,rfl⟩:=List.append_of_mem hm
    have hq:(a++b).Perm q:=(List.perm_middle.symm.trans h).cons_inv
    obtain ⟨t,ht,ho⟩:=ih (a++b) hq
    refine ⟨chainTrans (bubble s a b) (prependChain s t),?_,?_⟩
    · rw [chainTrans_swaps,prependChain_swaps,bubble_swaps]
      calc
        _≤a.length+(a++b).length^2:=Nat.add_le_add_left ht _
        _≤(a++s::b).length^2:=by
          simp only [List.length_append,List.length_cons]
          rw [show a.length+(b.length+1)=a.length+b.length+1 by omega,
            show (a.length+b.length+1)^2=(a.length+b.length)^2+2*(a.length+b.length)+1 by ring]
          omega
    · exact actualChainTransOnlySwaps432 _ _ (actualBubbleOnlySwaps432 s a b)
        (actualPrependChainOnlySwaps432 s t ho)

/-- Uniform cap on actual local swap prefixes of bounded length from
the physical start. Original positive signed curl base is at most
two additional retreat steps from that recorded prefix root. -/
def ActualLocalPrefixSquareCap432 (A:Cochain n)(x:Site n)(R:ℕ)(D:ℝ):Prop:=
  ∀a:List Step,a.length≤R→∀s t:Step,
    |actualLinearSignedSquare432 A (endSigned x a) s t|≤D

theorem actualSwapOnlyChainLocalCap432 (A:Cochain n)(x:Site n)(R:ℕ)(D:ℝ)
    {p q:List Step}(t:Chain p q)(ho:actualChainOnlySwaps432 t)
    (hp:p.length≤R)(h:ActualLocalPrefixSquareCap432 A x R D):
    actualLinearChainLocalCap432 A x D t:=by
  induction t with
  | nil=>trivial
  | @cons p q r e t ih=>
    cases e with
    | swap a b s w=>
      have ha:a.length≤R:=(show a.length≤(a++s::w::b).length by simp [List.length_append]).trans hp
      have hq:(a++w::s::b).length≤R:=by
        simpa only [List.length_append,List.length_cons] using hp
      exact ⟨by simpa [actualLinearEditCost432,editSwaps] using h a ha s w,
        ih ho.2 hq⟩
    | cancel a b s=>exact False.elim ho.1
    | insert a b s=>exact False.elim ho.1

/-- Actual padding inverse pairs contribute zero signed line sum. -/
theorem actualLinearPadding432 (A:Cochain n)(x:Site n)(p:List Step):
    sumSigned A x (padding p)=0:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    rcases s with j|j
    · change sumSigned A x (.inl j::.inr j::padding p)=0
      rw [show sumSigned A x (.inl j::.inr j::padding p)=sumSigned A x (padding p) from
        actualLinearCancelPath432 A x [] (padding p) (.inl j),ih]
    · exact ih x

theorem actualLinearPadRead432 (A:Cochain n)(x:Site n)(p q:List Step):
    sumSigned A x (p++padding q)=sumSigned A x p:=by
  rw [sumSigned_append,actualLinearPadding432,add_zero]

/-- True equal COVER lift discrepancy from bounded local prefix
square reads, with fixed-first conservative quadratic count. This
is the local cochain rectangle estimate: choose R=p+2q and pay
actual curl at true positive lower bases (at most R+2). -/
theorem actualLinearSameLiftLocal432 (A:Cochain n)(x:Site n)(p q:List Step)
    (hLift:SameLift p q)(D:ℝ)(hD:0≤D)
    (h:ActualLocalPrefixSquareCap432 A x (p.length+2*q.length) D):
    |sumSigned A x p-sumSigned A x q|≤((p.length+2*q.length:ℕ):ℝ)^2*D:=by
  obtain ⟨t,ht,ho⟩:=actualPermChainOnlySwapsCount432 _ _ (padding_perm p q hLift)
  have hp:(p++padding q).length≤p.length+2*q.length:=by
    rw [List.length_append]
    exact Nat.add_le_add_left (padding_length q) _
  have hc:=actualSwapOnlyChainLocalCap432 A x (p.length+2*q.length) D t ho hp h
  have hv:=actualLinearChainLocalBound432 A x D t hc
  rw [actualLinearPadRead432 A x p q,actualLinearPadRead432 A x q p] at hv
  have hs:chainSwaps t≤(p.length+2*q.length)^2:=
    ht.trans (Nat.pow_le_pow_left hp _)
  exact hv.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hD)

end XuGap.ActualNativePathEdit948
#print axioms XuGap.ActualNativePathEdit948.actualPermChainOnlySwapsCount432
#print axioms XuGap.ActualNativePathEdit948.actualLinearSameLiftLocal432
