import ActualOldOrdinaryOriginalPureSwapChain432
import ActualOldNativeAxialEdgeWeakFromPlaquettes432
import ActualOldOrdinaryOriginalTuplePath432
/-! Actual same-lift Stokes with a local prefix-radius hypothesis.
The actual padded permutation sorting program has only swaps, so
the swap anchors lie in prefixes of length ≤ initial padded word.
No global weak field or chosen independent sorting witness. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaPlaquette851
  XuGap.ActualNativePathEdit948 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualNativeAdjointPathLipschitz851
open scoped BigOperators
set_option maxHeartbeats 1500000
variable {N:ℕ}[NeZero N]

theorem actualOldOrdinaryOriginalOnlySwapLocalPrice432(U:Config N)(x:Site N)(D:ℕ)(δ:ℝ)
    (h:∀(a:List Step),a.length≤D→∀s t:Step,squarePrice U (endSigned x a) s t≤δ)
    {p q:List Step}(t:Chain p q)(hSwap:actualOldOrdinaryOriginalOnlySwapChain432 t)(hp:p.length≤D):
    chainPrice U x t≤(chainSwaps t:ℝ)*δ:=by
  induction t with
  | nil p=>simp [chainSwaps,chainPrice]
  | @cons p q r e t ih=>
    have hNext:q.length≤D:=by
      rw [←actualOldOrdinaryOriginalOnlySwapEditLength432 e hSwap.1];exact hp
    have hTail:=ih hSwap.2 hNext
    have he:editPrice U x e≤(editSwaps e:ℝ)*δ:=by
      cases e with
      | swap a b s w=>
        have ha:a.length≤D:=(by
          simp only [List.length_append,List.length_cons] at hp;omega)
        simpa [editPrice,editSwaps] using h a ha s w
      | cancel a b s=>simp [editPrice,editSwaps]
      | insert a b s=>simp [editPrice,editSwaps]
    simp only [chainPrice,chainSwaps,Nat.cast_add,add_mul]
    exact add_le_add he hTail

theorem actualOldOrdinaryOriginalSameLiftLocalAdjoint432(U:Config N)(x:Site N)(p q:List Step)
    (hLift:SameLift p q)(δ:ℝ)(hδ:0≤δ)
    (h:∀(a:List Step),a.length≤p.length+2*q.length→∀s t:Step,
      squarePrice U (endSigned x a) s t≤δ)(c e:Fin 3):
    ‖adMatrix (signedTransport U x p) c e-adMatrix (signedTransport U x q) c e‖≤
      2*((p.length+2*q.length:ℕ):ℝ)^2*δ:=by
  obtain ⟨t,hSwap,hCount⟩:=actualOldOrdinaryOriginalPermOnlySwap432 _ _ (padding_perm p q hLift)
  have hlen:(p++padding q).length≤p.length+2*q.length:=by
    rw [List.length_append]
    exact Nat.add_le_add_left (padding_length q) _
  have hc:chainPrice U x t≤(chainSwaps t:ℝ)*δ:=
    actualOldOrdinaryOriginalOnlySwapLocalPrice432 U x (p.length+2*q.length) δ h t hSwap hlen
  have hf:=chainChord U x t
  rw [pad_transport,pad_transport] at hf
  have hs:chainSwaps t≤(p.length+2*q.length)^2:=hCount.trans (Nat.pow_le_pow_left hlen _)
  have hs':(chainSwaps t:ℝ)≤((p.length+2*q.length:ℕ):ℝ)^2:=by exact_mod_cast hs
  have hF:=hf.trans (hc.trans (mul_le_mul_of_nonneg_right hs' hδ))
  have hA:=actualAdjointEntryChord (signedTransport U x p) (signedTransport U x q) c e
  have hR:=actualOldNativeFrobChordRelBound432 (signedTransport U x p) (signedTransport U x q)
  exact hA.trans (((mul_le_mul_of_nonneg_left (hR.trans hF) (by norm_num))).trans_eq (by ring))
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalOnlySwapLocalPrice432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalSameLiftLocalAdjoint432
