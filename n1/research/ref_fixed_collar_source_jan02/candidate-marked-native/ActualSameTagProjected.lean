import ActualSameTagShape
/-! Actual postprojection charged kernel: signed convolution and
finite-q/zero-moment receiver. Candidate native proof. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Tap.Charged
open Function Filter Metric Fir Lattice Laurent Next.Free Bloch Finset Lat Stationary Rush Cube Scroll SU Drapes Fir Peaks Dial Paige Brace Vault Fock Tulip Font Spire Nacre Ember Pec
open scoped Topology ContDiff BigOperators InnerProductSpace ComplexConjugate NNReal ENNReal Matrix Matrix.Norms.L2Operator Kronecker MatrixOrder Classical
open Tap Hake Urn
def revTrans (F:Cover→Pal):Cover→Pal:=fun x=>(F (-x))ᵀ
def revConj (F:Cover→Pal):Cover→Pal:=fun x=>(F x).map star
lemma rail_revTrans {m} {k:ℝ}{F:Cover→Pal}(h:RailP m F k):
    RailP m (revTrans F) k:=by
  intro i j
  have hp:=h j i
  have he(x:Cover):tweight m x=tweight m (-x):=by simp [tweight,Laurent.size]
  change Cp m (fun x=>F (-x) j i) k
  unfold Cp at *
  refine ⟨fun _=>by positivity,?_,?_⟩
  · simp_rw [he]
    exact ((Equiv.neg Cover).summable_iff).2 hp.2.1
  · simp_rw [he]
    rw [(Equiv.neg Cover).tsum_eq]
    exact hp.2.2
lemma rail_revConj {m}{k:ℝ}{F:Cover→Pal}(h:RailP m F k):
    RailP m (revConj F) k:=by
  intro i j
  simpa [revConj,Cp,norm_star] using h i j

lemma cart_revConj {N:Side}{m}{k:ℝ}{F:Cover→Pal}(h:RailP m F k):
    Rush.cart N (revConj F)=(Rush.cart N F).map star:=by
  ext ⟨x,i⟩ ⟨y,j⟩
  simp only [Rush.cart,Matrix.of_apply,Matrix.map_apply]
  rw [←map_tsum (starRingEnd ℂ) (Rush.wagon_sum (readsP h) (x,i) (y,j))]
  apply tsum_congr
  intro z
  rw [Rush.wagon_app,Rush.wagon_app]
  split_ifs
  · simp [revConj,star_mul,Rush.wind,Rush.fee_real]
  · simp

lemma cart_revTrans {N:Side}{m}{k:ℝ}{F:Cover→Pal}(h:RailP m F k):
    Rush.cart N (revTrans F)=(Rush.cart N F)ᵀ:=by
  ext ⟨x,i⟩ ⟨y,j⟩
  simp only [Rush.cart,Matrix.of_apply,Matrix.transpose_apply]
  rw [←(Equiv.neg Cover).tsum_eq]
  apply tsum_congr
  intro z
  rw [Rush.wagon_app,Rush.wagon_app]
  have hh:x+wrap N (-z)=y ↔ y+wrap N z=x:=by
    rw [map_neg];constructor <;> intro h' <;> rw [←h'] <;> abel
  rw [hh]
  split_ifs
  · have hw:=invert_wx x (-z)
    rw [show x+wrap N (-z)=y from hh.mpr (by assumption),neg_neg] at hw
    simp [revTrans,hw]
  · rfl

def projectedSame (j:ℕ)(M:Male)(b:Bool)(F:Cover→Pal):Cover→Pal:=
  let P:=Paw j M (!b)
  let Q:=if b then revConj P else P
  foldY (foldY (revTrans Q) F) Q

lemma projectedSame_rail (j m:ℕ)(p:1≤j):
    ∃ C:ℝ,0<C∧∀ (M:Male)(b:Bool)(F:Cover→Pal)(k:ℝ),
      RailP m F k→RailP m (projectedSame j M b F) (C*k):=by
  obtain ⟨B,hB,V⟩:=pawn_p j m p false
  obtain ⟨D,hD,W⟩:=pawn_p j m p true
  let E:=max B D
  let l:=Fintype.card (coneA SU.Slot)
  refine ⟨l*l*E*E,by positivity,fun M b F k h=>?_⟩
  let Q:=if b then revConj (Paw j M (!b)) else Paw j M (!b)
  have hQ:RailP m Q E:=by
    cases b
    · intro i j
      have hv:=W M i j
      exact ⟨hv.1,hv.2.1,hv.2.2.trans (le_max_right ..)⟩
    · intro i j
      have hv:=rail_revConj (V M) i j
      exact ⟨hv.1,hv.2.1,hv.2.2.trans (le_max_left ..)⟩
  have H:=foldYP (foldYP (rail_revTrans hQ) h) hQ
  convert H using 1 <;> simp [projectedSame,Q,l] <;> ring

lemma moments_from_actual_read {m}{k:ℝ}{I:Cover→Pal}{W:Momentum→Pal}
    (h:RailP m I k)(r:Reads I W)(z:NullW W)(p:1≤m):ChargedMoments m I k:=by
  exact ⟨h,fun i j=>(valueK r z h p i j).1,
    fun i j d=>(valueK r z h p i j).2 d⟩

lemma projectedSame_cart {N:Side} (j m:ℕ)(p:1≤j)(M:Male)(b:Bool)
    (F:Cover→Pal)(k:ℝ)(h:RailP m F k):
    let P:=skewE j M (!b) N 1
    let C:=cwing b P
    love N (Rush.cart N (projectedSame j M b F))=
      Cᵀ*love N (Rush.cart N F)*C:=by
  intro P C
  obtain ⟨B,hB,V⟩:=pawn_p j m p false
  obtain ⟨D,hD,W⟩:=pawn_p j m p true
  let F0:=Paw j M (!b)
  have h0:RailP m F0 (if b then B else D):=by
    cases b
    · exact W M
    · exact V M
  let Q:=if b then revConj F0 else F0
  have hQ:RailP m Q (if b then B else D):=by
    cases b
    · exact h0
    · exact rail_revConj h0
  have hT:=rail_revTrans hQ
  have hF:=foldYP hT h
  have hfold(A B:Cover→Pal)(a b:ℝ)(hA:RailP m A a)(hB:RailP m B b):
      Rush.cart N (foldY A B)=Rush.cart N A*Rush.cart N B:=by
    let X:=fun p:Momentum=>Matrix.of fun i j=>Laurent.read (fun z=>A z i j) p
    let Y:=fun p:Momentum=>Matrix.of fun i j=>Laurent.read (fun z=>B z i j) p
    have hx:Reads A X:=readsP hA
    have hy:Reads B Y:=readsP hB
    rw [cart_traded (reads_fold hA hB hx hy),cart_traded hx,cart_traded hy,pilesP]
  have hc:love N (Rush.cart N Q)=C:=by
    cases b
    · exact snapP j p M true
    · change love N (Rush.cart N (revConj F0))=(skewE j M false N 1).map star
      rw [cart_revConj h0,←snapP j p M false]
      rfl
  have ht:love N (Rush.cart N (revTrans Q))=Cᵀ:=by
    rw [cart_revTrans hQ,←hc]
    rfl
  change love N (Rush.cart N (foldY (foldY (revTrans Q) F) Q))=_
  rw [hfold _ _ _ _ hF hQ,hfold _ _ _ _ hT h,map_mul,map_mul,hc,ht]
end YM.CF.Tap.Charged
