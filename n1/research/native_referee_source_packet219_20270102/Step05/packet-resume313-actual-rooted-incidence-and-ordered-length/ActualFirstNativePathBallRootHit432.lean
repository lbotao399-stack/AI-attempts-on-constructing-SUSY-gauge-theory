import ActualFirstNativeCoverReach432
import ActualFirstNativeForestEdgePath432

/-! Before-period incidence cap of actual chosen tree roots. The
local physical square hull is the actual integer cover image; reverse
the real canonical witness and append the actual selected forest path.
Count only native positive stored links and their three colors, with
no global N count and no substitution of nearest wrapped paths. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
noncomputable section
local instance : BEq Step := instBEqOfDecidableEq
variable {n:ℕ}[NeZero n]

theorem actualFirstNativePathBallWitness432 (x y:Site n)(R:ℕ)
    (hy:y∈actualFirstNativePathBall432 x R):
    ∃p:List Step,p.length≤4*R ∧ endSigned x p=y:=by
  classical
  unfold actualFirstNativePathBall432 at hy
  obtain ⟨q,_,hq⟩:=Finset.mem_image.mp hy
  let d:LiftVector:=fun i=>((q i).val:ℤ)-(R:ℤ)
  have hd:∀i,|d i|≤(R:ℤ):=by
    intro i
    have h:((q i).val:ℤ)<2*(R:ℤ)+1:=by exact_mod_cast (q i).isLt
    have h0:0≤((q i).val:ℤ):=by positivity
    exact abs_le.mpr (by dsimp [d];omega)
  exact ⟨canonicalRoute d,actualFirstNativeCanonicalLengthBound432 R d hd,hq⟩

theorem actualFirstNativeReverseLength432(p:List Step):
    (reverseGaugeRoute p).length=p.length:=by
  induction p with
  | nil=>rfl
  | cons s p ih=>simp [reverseGaugeRoute,ih]

theorem actualFirstNativePathBallTreeHit432(F:ActualAuxiliaryForestPaths n)
    (x y:Site n)(R:ℕ)(hy:y∈actualFirstNativePathBall432 (F.root x) R):
    x∈actualFirstNativePathBall432 y (4*R+F.bound):=by
  obtain ⟨p,hp,he⟩:=actualFirstNativePathBallWitness432 (F.root x) y R hy
  let w:=reverseGaugeRoute p++F.route x
  have hw:w.length≤4*R+F.bound:=by
    dsimp [w]
    rw [List.length_append,actualFirstNativeReverseLength432]
    exact Nat.add_le_add hp (F.length_bound x)
  have hend:endSigned y w=x:=by
    dsimp [w]
    rw [endSigned_append,←he,actualGaugeReverseEnd,F.endpoint]
  rw [←hend]
  exact actualFirstNativePathBallMem432 y _ w hw

/-- Fixing one base square and one color, the raw link marks whose
chosen root hull contains it are contained in an actual finite path
ball at that square times four axes, with no volume factor. -/
theorem actualFirstNativePathBallLinkHitCard432(F:ActualAuxiliaryForestPaths n)
    (y:Site n)(R:ℕ)(c:Fin 3):
    (Finset.univ.filter (fun q:Link n×Fin 3=>
      q.2=c ∧ y∈actualFirstNativePathBall432 (F.root q.1.1) R)).card≤
      4*(2*(4*R+F.bound)+1)^4:=by
  classical
  let S:=actualFirstNativePathBall432 y (4*R+F.bound)
  let T:=((S.product (Finset.univ:Finset (Fin 4))).product {c})
  have hsub:(Finset.univ.filter (fun q:Link n×Fin 3=>
      q.2=c ∧ y∈actualFirstNativePathBall432 (F.root q.1.1) R))⊆T:=by
    intro q hq
    have h:= (Finset.mem_filter.mp hq).2
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_product.mpr ⟨?_,Finset.mem_univ _⟩,by simpa using h.1⟩
    exact actualFirstNativePathBallTreeHit432 F q.1.1 y R h.2
  calc
    _≤T.card:=Finset.card_le_card hsub
    _=4*S.card:=by simp [T,Finset.card_product];omega
    _≤_:=Nat.mul_le_mul_left 4 (actualFirstNativePathBallCard432 y (4*R+F.bound))

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstNativePathBallLinkHitCard432
