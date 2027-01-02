import ActualFirstNativeHardPhysicalUltraBase432
import ActualFirstNativeHardQ1Ultra432

/-! ActualFirstNativeFineSquareLocalEnergy432 exact physical source -/

/-! Literal actual raw positive Wilson fine rows. The local curvature
budget is the sum of the genuine six positive orientations at actual
rooted cover sites, fixed physical color. No fitted source or global
volume factor. All signed square edits use this exact local budget. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeAdditiveAxialCurl851
open scoped BigOperators
noncomputable section
variable (N M:ℕ+)(L J:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

def actualFirstNativeFineSquareRows432 (x:Site (N*2).val)(R:ℕ)(c:Fin 3):
    Finset (ActualFirstNativeUncutRow432 N M):=by
  classical
  exact (((actualFirstNativePathBall432 x R).product (Finset.univ:Finset HistTwo)).product {c}).image Sum.inl

theorem actualFirstNativeFineSquareRowsCard432(x:Site (N*2).val)(R:ℕ)(c:Fin 3):
    (actualFirstNativeFineSquareRows432 N M x R c).card≤(2*R+1)^4*Fintype.card HistTwo:=by
  classical
  unfold actualFirstNativeFineSquareRows432
  calc
    _≤_:=Finset.card_image_le
    _=(actualFirstNativePathBall432 x R).card*Fintype.card HistTwo:=by simp [Finset.card_product]
    _≤_:=Nat.mul_le_mul_right _ (actualFirstNativePathBallCard432 x R)

/-- An arbitrary oriented physical curl is precisely one actual raw
positive E1 row, its negative, or zero on coincident axes. -/
theorem actualFirstNativeFineSquareLocalCap432
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (κ:ℝ)(A:ActualFirstNativePotential432 (N*2).val)
    (x y:Site (N*2).val)(R:ℕ)(hy:y∈actualFirstNativePathBall432 x R)
    (i j:Fin 4)(c:Fin 3):
    |curl (fun e=>A (e,c)) y i j|≤
      ∑r∈actualFirstNativeFineSquareRows432 N M x R c,
        |actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ A 0 r|:=by
  classical
  let E:=actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ A 0
  have hp:∀a b:Fin 4,a<b→|curl (fun e=>A (e,c)) y a b|≤
      ∑r∈actualFirstNativeFineSquareRows432 N M x R c,|E r|:=by
    intro a b h
    let f:=actualOldPositivePairHistTwo432 a b h
    let r:ActualFirstNativeUncutRow432 N M:=.inl ((y,f),c)
    have hr:r∈actualFirstNativeFineSquareRows432 N M x R c:=by
      unfold actualFirstNativeFineSquareRows432
      apply Finset.mem_image.mpr
      exact ⟨((y,f),c),Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hy,Finset.mem_univ _⟩,Finset.mem_singleton_self _⟩,rfl⟩
    have he:E r=curl (fun e=>A (e,c)) y a b:=by
      change curl (fun e=>A (e,c)) y (orderedFaceAxis f 0) (orderedFaceAxis f 1)=_
      rw [(actualOldPositivePairHistTwoAxes432 a b h).1,(actualOldPositivePairHistTwoAxes432 a b h).2]
    rw [←he]
    exact Finset.single_le_sum (f:=fun r=>|E r|) (fun _ _=>abs_nonneg _) hr
  rcases lt_trichotomy i j with h|h|h
  · exact hp i j h
  · subst j
    simp only [curl]
    have hh:(A ((y,i),c)+A ((advance y i,i),c)-A ((advance y i,i),c)-A ((y,i),c):ℝ)=0:=by ring
    rw [hh,abs_zero]
    exact Finset.sum_nonneg (fun _ _=>abs_nonneg _)
  · have he:curl (fun e=>A (e,c)) y i j= -curl (fun e=>A (e,c)) y j i:=by unfold curl;ring
    rw [he,abs_neg]
    exact hp j i h

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeFineSquareRowsCard432
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeFineSquareLocalCap432

/-! ActualFirstNativeFineSquareRowHit432 exact physical source -/

/-! Actual repeated fixed square/color physical support hits across
all raw positive links. Uses the actual chosen forest root incidence,
not volume count; noise rows are absent from the fine-square cover. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
noncomputable section
local instance (p:Prop) : Decidable p := Classical.propDecidable p
variable (N M:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

theorem actualFirstNativeFineSquareRowHit432
    (F:ActualAuxiliaryForestPaths (N*2).val)(R:ℕ)(r:ActualFirstNativeUncutRow432 N M):
    (Finset.univ.filter (fun q:Link (N*2).val×Fin 3=>
      r∈actualFirstNativeFineSquareRows432 N M (F.root q.1.1) R q.2)).card≤
      4*(2*(4*R+F.bound)+1)^4:=by
  classical
  cases r with
  | inl r=>
    let S:=Finset.univ.filter (fun q:Link (N*2).val×Fin 3=>
      q.2=r.2∧r.1.1∈actualFirstNativePathBall432 (F.root q.1.1) R)
    have hs:(Finset.univ.filter (fun q:Link (N*2).val×Fin 3=>
      Sum.inl r∈actualFirstNativeFineSquareRows432 N M (F.root q.1.1) R q.2))⊆S:=by
      intro q hq
      have h:Sum.inl r∈actualFirstNativeFineSquareRows432 N M (F.root q.1.1) R q.2:=
        (Finset.mem_filter.mp hq).2
      unfold actualFirstNativeFineSquareRows432 at h
      obtain ⟨v,hv,he⟩:=Finset.mem_image.mp h
      have hv':v=r:=Sum.inl.inj he
      subst v
      have hw:=Finset.mem_product.mp hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
        simpa using And.intro (Finset.mem_singleton.mp hw.2).symm (Finset.mem_product.mp hw.1).1⟩
    exact (Finset.card_le_card hs).trans (actualFirstNativePathBallLinkHitCard432 F r.1.1 R r.2)
  | inr r=>
    have h:(Finset.univ.filter (fun q:Link (N*2).val×Fin 3=>
      Sum.inr r∈actualFirstNativeFineSquareRows432 N M (F.root q.1.1) R q.2))=∅:=by
      ext q
      constructor
      · intro hq
        have hh:Sum.inr r∈actualFirstNativeFineSquareRows432 N M (F.root q.1.1) R q.2:=(Finset.mem_filter.mp hq).2
        obtain ⟨v,hv,hvEq⟩:=Finset.mem_image.mp hh
        cases hvEq
      · intro hq
        exact (Finset.notMem_empty q hq).elim
    rw [h,Finset.card_empty]
    exact Nat.zero_le _

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeFineSquareRowHit432

/-! ActualFirstNativeLocalConstantCurlForce432 exact physical source -/

/-! Local exact stationary Wilson force for the physical affine
constant-curl calibration. Only plaquettes actually incident to the
chosen native stored edge need have that curl. Replacements outside
the support are multiplied by literal zero signed incidence, no
periodic affine field or constant AP momentum asserted. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualFirstNativeSumAdvance432(f:Site n→ℝ)(i:Fin 4):
    (∑x:Site n,f (advance x i))=∑x:Site n,f x:=by
  let E:Site n≃Site n:=
    ⟨fun x=>advance x i,fun x=>retreat x i,fun x=>retreat_advance x i,fun x=>advance_retreat x i⟩
  exact Equiv.sum_comp E f

theorem actualFirstNativeCurlSumZero432(A:Cochain n)(i j:Fin 4):
    (∑x:Site n,curl A x i j)=0:=by
  unfold curl
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [actualFirstNativeSumAdvance432 (fun x=>A (x,j)) i,
    actualFirstNativeSumAdvance432 (fun x=>A (x,i)) j]
  ring

theorem actualFirstNativeLocalConstantCurlForce432(A H:Cochain n)
    (F:HistTwo→ℝ)
    (hLocal:∀x f,curl H x (orderedFaceAxis f 0) (orderedFaceAxis f 1)≠0→
      curl A x (orderedFaceAxis f 0) (orderedFaceAxis f 1)=F f):
    (∑p:RegisteredFace n,curl H p.1 (orderedFaceAxis p.2 0) (orderedFaceAxis p.2 1)*
      curl A p.1 (orderedFaceAxis p.2 0) (orderedFaceAxis p.2 1))=0:=by
  classical
  let a:=fun (x:Site n) (f:HistTwo)=>curl H x (orderedFaceAxis f 0) (orderedFaceAxis f 1)
  let b:=fun (x:Site n) (f:HistTwo)=>curl A x (orderedFaceAxis f 0) (orderedFaceAxis f 1)
  calc
    _=∑x:Site n,∑f:HistTwo,a x f*b x f:=by rw [Fintype.sum_prod_type]
    _=∑x:Site n,∑f:HistTwo,a x f*F f:=by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro f _
      by_cases h:a x f=0
      · simp [h]
      · have hb:b x f=F f:=hLocal x f h
        rw [hb]
    _=∑f:HistTwo,∑x:Site n,a x f*F f:=Finset.sum_comm
    _=0:=by
      apply Finset.sum_eq_zero
      intro f _
      rw [←Finset.sum_mul]
      unfold a
      rw [actualFirstNativeCurlSumZero432,zero_mul]

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeCurlSumZero432
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeLocalConstantCurlForce432

/-! ActualFirstNativeLocalStationaryForce432 exact physical source -/

/-! Exact local force of full original first signed quadratic row
functional at an actual native strike. The raw Wilson flux cancels on
the literal positive-face roster (only strike-incident curls enter);
actual soft noise vanishes wherever its true linear strike read is
nonzero. This is a local statement, not a periodic affine minimizer. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeAdditiveAxialCurl851
open scoped BigOperators
noncomputable section
variable (N M:ℕ+)(L J:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualFirstNativeLocalStationaryForce432
    (cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
    (S:ActualFirstSignedChannel432→ActualFirstSharedProtectedSiteTable432 N M L J (I:=I))
    (κ:ℝ)(A H:ActualFirstNativePotential432 (N*2).val)(B:ActualFirstNativePotential432 M.val)
    (F:Fin 3→HistTwo→ℝ)
    (hLocal:∀c x f,curl (fun e=>H (e,c)) x (orderedFaceAxis f 0) (orderedFaceAxis f 1)≠0→
      curl (fun e=>A (e,c)) x (orderedFaceAxis f 0) (orderedFaceAxis f 1)=F c f)
    (hNoise:∀p:ActualFirstSignedChannel432×Link M.val×Fin 3,
      actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ H 0 (.inr p)≠0→
      actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ A B (.inr p)=0):
    (∑r:ActualFirstNativeUncutRow432 N M,
      actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ H 0 r*
      actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ A B r)=0:=by
  classical
  rw [Fintype.sum_sum_type]
  have hFine:(∑p:RegisteredFace (N*2).val×Fin 3,
      actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ H 0 (.inl p)*
      actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ A B (.inl p))=0:=by
    rw [Fintype.sum_prod_type]
    simp only [actualFirstNativeUncutE1432]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro c _
    exact actualFirstNativeLocalConstantCurlForce432 (fun e=>A (e,c)) (fun e=>H (e,c)) (F c) (hLocal c)
  have hNoise0:(∑p:ActualFirstSignedChannel432×Link M.val×Fin 3,
      actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ H 0 (.inr p)*
      actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ A B (.inr p))=0:=by
    apply Finset.sum_eq_zero
    intro p _
    by_cases h:actualFirstNativeUncutE1432 N M L J hL hNM cutF cutN S κ H 0 (.inr p)=0
    · rw [h,zero_mul]
    · rw [hNoise p h,mul_zero]
  rw [hFine,hNoise0,add_zero]

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstNativeLocalStationaryForce432
