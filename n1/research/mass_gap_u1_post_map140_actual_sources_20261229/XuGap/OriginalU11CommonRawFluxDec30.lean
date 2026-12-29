import XuGap.OriginalU11RawFluxCore851
namespace XuGap.NativeSchwartz
noncomputable section
open scoped InnerProductSpace
variable {H0 H1 V:Type}
 [NormedAddCommGroup H0] [InnerProductSpace ℂ H0] [CompleteSpace H0]
 [NormedAddCommGroup H1] [InnerProductSpace ℂ H1] [CompleteSpace H1]
 [AddCommGroup V] [Module ℂ V]
 (S0:JointSpectrum H0) (S1:JointSpectrum H1)
 (K0:OriginalU11RawFlux851 (V:=V) S0)
 (L1:V →ₗ[ℂ] S1.resolution.smooth)

def OriginalCommonRawGramDec30 : Prop :=
  ∀ u v:V, ⟪(K0.read u:H0),(K0.read v:H0)⟫_ℂ =
           ⟪(L1 u:H1),(L1 v:H1)⟫_ℂ

def OriginalCommonEnergyGraphDec30 : Prop :=
  ∀ m:ℕ, ∀ w:V, S0.resolution.pieces.p m (K0.read w) =
                   S1.resolution.pieces.p m (L1 w)

omit [CompleteSpace H0] [CompleteSpace H1] in
theorem originalCommonWordZeroDec30
    (hG:OriginalCommonRawGramDec30 S0 S1 K0 L1)
    (w:V) (h:K0.read w=0):L1 w=0 := by
  have hh:=hG w w
  rw [h,Submodule.coe_zero,inner_zero_left] at hh
  apply Subtype.ext
  exact inner_self_eq_zero.mp hh.symm

omit [CompleteSpace H0] [CompleteSpace H1] in
theorem originalCommonWordEqDec30
    (hG:OriginalCommonRawGramDec30 S0 S1 K0 L1)
    (u v:V) (h:K0.read u=K0.read v):L1 u=L1 v := by
  have hh:K0.read (u-v)=0:=by rw [map_sub,h,sub_self]
  have hz:=originalCommonWordZeroDec30 S0 S1 K0 L1 hG _ hh
  rw [map_sub] at hz
  exact sub_eq_zero.mp hz

omit [CompleteSpace H0] [CompleteSpace H1] in
theorem originalCommonWordRegularDec30
    (hE:OriginalCommonEnergyGraphDec30 S0 S1 K0 L1)
    (A:Module.End ℂ V)
    (h:OriginalRawWordRegular851 S0 K0.read A):
    OriginalRawWordRegular851 S1 L1 A := by
  intro m
  obtain ⟨k,C,hC,hb⟩:=h m
  refine ⟨k,C,hC,fun w=>?_⟩
  rw [←hE m (A w),←hE k w]
  exact hb w

def originalCommonRawFluxDec30
    (hG:OriginalCommonRawGramDec30 S0 S1 K0 L1)
    (hE:OriginalCommonEnergyGraphDec30 S0 S1 K0 L1)
    (hW:OriginalWordGraphDense851 S1 (LinearMap.range L1)):
    OriginalU11RawFlux851 (V:=V) S1 where
  read := L1
  graphDense := hW
  p := K0.p
  q := K0.q
  bar := K0.bar
  pAdj := by
    intro j u v
    rw [←hG (K0.p j u) v, ←hG u (K0.p j v)]
    exact K0.pAdj j u v
  adj := by
    intro i u v
    rw [←hG (K0.q i u) v, ←hG u (K0.bar i v)]
    exact K0.adj i u v
  mixed := by
    intro i j w
    rw [←map_smul]
    apply originalCommonWordEqDec30 S0 S1 K0 L1 hG
    rw [map_smul]
    exact K0.mixed i j w
  qq := by
    intro i j w
    exact originalCommonWordZeroDec30 S0 S1 K0 L1 hG _ (K0.qq i j w)
  bb := by
    intro i j w
    exact originalCommonWordZeroDec30 S0 S1 K0 L1 hG _ (K0.bb i j w)
  pq := fun j i w=>originalCommonWordEqDec30 S0 S1 K0 L1 hG _ _ (K0.pq j i w)
  pb := fun j i w=>originalCommonWordEqDec30 S0 S1 K0 L1 hG _ _ (K0.pb j i w)
  pReg := fun j=>originalCommonWordRegularDec30 S0 S1 K0 L1 hE _ (K0.pReg j)
  qReg := fun i=>originalCommonWordRegularDec30 S0 S1 K0 L1 hE _ (K0.qReg i)
  bReg := fun i=>originalCommonWordRegularDec30 S0 S1 K0 L1 hE _ (K0.bReg i)

#print axioms originalCommonWordZeroDec30
#print axioms originalCommonWordEqDec30
#print axioms originalCommonWordRegularDec30
#print axioms originalCommonRawFluxDec30
end
end XuGap.NativeSchwartz
