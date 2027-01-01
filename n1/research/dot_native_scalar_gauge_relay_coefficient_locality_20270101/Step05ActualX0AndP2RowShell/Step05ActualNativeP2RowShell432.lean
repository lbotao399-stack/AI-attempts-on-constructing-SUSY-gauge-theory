import Step05ActualNativeGaugeCellShell432
import Step05ActualNativeSignedWaveGeometry432
import Step05ActualNativeJointGram432

/-! Full original P2 row roster in the native centered metric:
all signed channels, six physical faces, both F and E roles and
three colors, plus four physical coarse bonds/three colors.
No use of selected A.L or of a global volume cardinality. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeInverseShell851
open scoped Matrix BigOperators
variable (N M:ℕ+)
local instance p2ShellN:NeZero N.val:=⟨N.ne_zero⟩
local instance p2ShellM:NeZero M.val:=⟨M.ne_zero⟩
local instance p2ShellMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Row" => RawTopNativeJointRow432 N M

def rawTopNativeP2RowAnchor432(L:ℕ)(cut center:RawTopOrdinaryCoordinate432 N):Row→NativeSite M.val:=
  Sum.elim (fun p=>nativeCenteredParent (m:=M.val) L (rawTopOrdinarySignedNativeSite432 N cut center p.1 p.2.1.1))
    (fun p=>toNativeSite p.1.1)

private theorem rawTopNativeRowFineCount432 {H X F C B:Type}[Fintype H][Fintype X][Fintype F][Fintype C][Fintype B]
    (f:H→X→ℝ):
    (∑r:H×(X×F×C)×B,f r.1 r.2.1.1)=
      ∑h:H,(Fintype.card B:ℝ)*(Fintype.card F:ℝ)*(∑x:X,∑c:C,f h x):=by
  classical
  simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  apply Finset.sum_congr rfl
  intro h _
  simp_rw [←mul_assoc,←Finset.mul_sum]
  rw [Fintype.card_prod]
  push_cast
  ring
private theorem rawTopNativeRowNoiseCount432 {X J C:Type}[Fintype X][Fintype J][Fintype C](f:X→ℝ):
    (∑r:(X×J)×C,f r.1.1)=(Fintype.card J:ℝ)*(Fintype.card C:ℝ)*(∑x:X,f x):=by
  classical
  simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  simp_rw [←mul_assoc,←Finset.mul_sum]
theorem rawTopNativeP2RowShell432(L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
    (cut center:RawTopOrdinaryCoordinate432 N)(η:ℝ)(hη:0<η)(z:NativeSite M.val):
    ∑r:Row,Real.exp (-η*dist z (rawTopNativeP2RowAnchor432 N M L cut center r))≤
      (2*(Fintype.card HistTwo:ℝ)*(Fintype.card RawTopOrdinarySignedChannel432:ℝ)*3*(L:ℝ)^4+12)*nativeShellConstant η:=by
  classical
  let f:=fun h:RawTopOrdinarySignedChannel432=>fun x:Site N.val=>Real.exp (-η*dist z
    (nativeCenteredParent (m:=M.val) L (rawTopOrdinarySignedNativeSite432 N cut center h x)))
  have hSigned(h:RawTopOrdinarySignedChannel432):
      ∑x:Site N.val,∑c:Fin 3,f h x≤3*(L:ℝ)^4*nativeShellConstant η:=by
    let E:=Equiv.prodCongr (rawTopNativeSignedSiteEquiv432 (N:=N) cut center h) (Equiv.refl (Fin 3))
    have he:(∑x:Site N.val,∑c:Fin 3,f h x)=∑q:RawTopOriginalGaugeSite432 N,Real.exp (-η*dist z (rawTopNativeFineGaugeAnchor432 N M L q)):=by
      have hh: (∑q:Site N.val×Fin 3,f h q.1)=∑x:Site N.val,∑c:Fin 3,f h x:=
        Fintype.sum_prod_type (fun q:Site N.val×Fin 3=>f h q.1)
      rw [←hh]
      exact Fintype.sum_equiv E _ _ (fun _=>rfl)
    rw [he]
    exact rawTopNativeGaugeCellShell432 N M L hL hNM η hη z
  have hCoarse:(∑y:Site M.val,Real.exp (-η*dist z (toNativeSite y)))≤nativeShellConstant η:=by
    have he:(∑y:Site M.val,Real.exp (-η*dist z (toNativeSite y)))=∑y:NativeSite M.val,Real.exp (-η*dist z y):=
      Fintype.sum_equiv (actualOldNativeSiteEquiv432 M) _ _ (fun _=>rfl)
    rw [he]
    exact actualNativeShellSum (G:=NativeSite M.val) (fun x=>x) (fun _=>(0,0))
      (fun x y h=>congrArg Prod.fst h) z η hη
  rw [Fintype.sum_sum_type]
  change (∑r:RawTopOrdinarySignedChannel432×RawTopNativeFineFaceColor432 N×Bool,f r.1 r.2.1.1)+
    (∑r:(Site M.val×Fin 4)×Fin 3,Real.exp (-η*dist z (toNativeSite r.1.1)))≤_
  rw [rawTopNativeRowFineCount432]
  have hNc:=rawTopNativeRowNoiseCount432 (X:=Site M.val) (J:=Fin 4) (C:=Fin 3)
    (fun y=>Real.exp (-η*dist z (toNativeSite y)))
  rw [hNc]
  simp only [Fintype.card_bool,Fintype.card_fin,Nat.cast_ofNat]
  have hFine:(∑h:RawTopOrdinarySignedChannel432,(2*(Fintype.card HistTwo:ℝ))*(∑x:Site N.val,∑c:Fin 3,f h x))≤
      2*(Fintype.card HistTwo:ℝ)*(Fintype.card RawTopOrdinarySignedChannel432:ℝ)*3*(L:ℝ)^4*nativeShellConstant η:=by
    calc
      _≤∑h:RawTopOrdinarySignedChannel432,(2*(Fintype.card HistTwo:ℝ))*(3*(L:ℝ)^4*nativeShellConstant η):=
        Finset.sum_le_sum fun h _=>mul_le_mul_of_nonneg_left (hSigned h) (by positivity)
      _=_:=by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ];ring
  have hNoise:4*3*(∑y:Site M.val,Real.exp (-η*dist z (toNativeSite y)))≤12*nativeShellConstant η:=by
    simpa only [show (4:ℝ)*3=12 by norm_num] using mul_le_mul_of_nonneg_left hCoarse (show (0:ℝ)≤12 by norm_num)
  exact (add_le_add hFine hNoise).trans_eq (by ring)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeP2RowShell432
