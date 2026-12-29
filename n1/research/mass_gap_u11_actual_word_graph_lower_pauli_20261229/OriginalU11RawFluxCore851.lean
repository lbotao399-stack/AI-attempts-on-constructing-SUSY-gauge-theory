import XuGap.OriginalU11WordMapExtend851
import XuGap.OriginalU11WordKernel851
import XuGap.OriginalU11RealGenerators851

/-! Original reconstructed charge maps on the full physical smooth
core are constructed from the actual OS word read, fluxes, quotient
relations, and original graph bounds. No global Q, bar or P operator
is supplied as a premise. -/
noncomputable section
open scoped InnerProductSpace
namespace XuGap.NativeSchwartz
variable {H V:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [AddCommGroup V] [Module ℂ V] (S:JointSpectrum H)

def originalRawWordBispinor851 (P:Fin 4→Module.End ℂ V) (i j:Fin 2):Module.End ℂ V :=
  if i=j then if i=0 then P 0+P 3 else P 0-P 3
  else if i=0 then P 1-Complex.I • P 2 else P 1+Complex.I • P 2

def OriginalRawWordRegular851 (L : V →ₗ[ℂ] S.resolution.smooth) (A:Module.End ℂ V):Prop :=
  ∀ m:ℕ,∃ k:ℕ,∃ C:ℝ,0≤C ∧ ∀ w:V,
    S.resolution.pieces.p m (L (A w))≤C*S.resolution.pieces.p k (L w)

structure OriginalU11RawFlux851 where
  read : V →ₗ[ℂ] S.resolution.smooth
  graphDense : OriginalWordGraphDense851 S (LinearMap.range read)
  p : Fin 4→Module.End ℂ V
  q : Fin 2→Module.End ℂ V
  bar : Fin 2→Module.End ℂ V
  pAdj : ∀ j u v,⟪(read (p j u):H),(read v:H)⟫_ℂ =
    ⟪(read u:H),(read (p j v):H)⟫_ℂ
  adj : ∀ i u v,⟪(read (q i u):H),(read v:H)⟫_ℂ =
    ⟪(read u:H),(read (bar i v):H)⟫_ℂ
  mixed : ∀ i j w,read (q i (bar j w)+bar j (q i w)) =
    (2:ℂ) • read (originalRawWordBispinor851 p i j w)
  qq : ∀ i j w,read (q i (q j w)+q j (q i w))=0
  bb : ∀ i j w,read (bar i (bar j w)+bar j (bar i w))=0
  pq : ∀ j i w,read (p j (q i w))=read (q i (p j w))
  pb : ∀ j i w,read (p j (bar i w))=read (bar i (p j w))
  pReg : ∀ j,OriginalRawWordRegular851 S read (p j)
  qReg : ∀ i,OriginalRawWordRegular851 S read (q i)
  bReg : ∀ i,OriginalRawWordRegular851 S read (bar i)

variable (L:V →ₗ[ℂ] S.resolution.smooth) (A:Module.End ℂ V)
  (hKernel:∀ u:V,L u=0→L (A u)=0)
  (hW:OriginalWordGraphDense851 S (LinearMap.range L))
  (hReg:OriginalRawWordRegular851 S L A)

include hReg in
omit [CompleteSpace H] in
theorem originalRawWord_imageRegular851 :
    OriginalU11WordMapRegular851 S (LinearMap.range L) (originalWordActionOnImage851 S L A hKernel):=by
  intro m
  obtain ⟨k,C,hC,hb⟩:=hReg m
  refine ⟨k,C,hC,fun w=>?_⟩
  change S.resolution.pieces.p m (L (A (originalWordPreimage851 S L w)))≤_
  rw [←originalWordPreimage_read851 S L w]
  exact hb _

def originalRawWord_extend851:Module.End ℂ S.resolution.smooth :=
  originalU11WordMap_extend851 S (LinearMap.range L) hW
    (originalWordActionOnImage851 S L A hKernel) (originalRawWord_imageRegular851 S L A hKernel hReg)

theorem originalRawWord_extendRead851 (w:V):
    originalRawWord_extend851 S L A hKernel hW hReg (L w)=L (A w):=by
  change originalU11WordMap_extend851 S (LinearMap.range L) hW
    (originalWordActionOnImage851 S L A hKernel) (originalRawWord_imageRegular851 S L A hKernel hReg)
    (L.rangeRestrict w).val=_
  rw [originalU11WordMap_extend_read851,originalWordActionOnImage_read851]

theorem originalRawWord_extendRegular851 :
    ActualSeminormRegular S (originalRawWord_extend851 S L A hKernel hW hReg):=
  originalU11WordMap_extend_regular851 S (LinearMap.range L) hW
    (originalWordActionOnImage851 S L A hKernel) (originalRawWord_imageRegular851 S L A hKernel hReg)

variable (K:OriginalU11RawFlux851 (V:=V) S)

def originalRawP851 (j:Fin 4):Module.End ℂ S.resolution.smooth :=
  originalRawWord_extend851 S K.read (K.p j)
    (originalWordFlux_kernelQ851 S K.read (K.p j) (K.p j) (K.pAdj j)) K.graphDense (K.pReg j)

def originalRawQ851 (i:Fin 2):Module.End ℂ S.resolution.smooth :=
  originalRawWord_extend851 S K.read (K.q i)
    (originalWordFlux_kernelQ851 S K.read (K.q i) (K.bar i) (K.adj i)) K.graphDense (K.qReg i)

def originalRawBar851 (i:Fin 2):Module.End ℂ S.resolution.smooth :=
  originalRawWord_extend851 S K.read (K.bar i)
    (originalWordFlux_kernelBar851 S K.read (K.q i) (K.bar i) (K.adj i)) K.graphDense (K.bReg i)

theorem originalRawP_read851 (j:Fin 4) (w:V):
    originalRawP851 S K j (K.read w)=K.read (K.p j w):=originalRawWord_extendRead851 S _ _ _ _ _ _

theorem originalRawQ_read851 (i:Fin 2) (w:V):
    originalRawQ851 S K i (K.read w)=K.read (K.q i w):=originalRawWord_extendRead851 S _ _ _ _ _ _

theorem originalRawBar_read851 (i:Fin 2) (w:V):
    originalRawBar851 S K i (K.read w)=K.read (K.bar i w):=originalRawWord_extendRead851 S _ _ _ _ _ _

theorem originalRawBispinor_read851 (i j:Fin 2) (w:V):
    K.read (originalRawWordBispinor851 K.p i j w)=
      bispinor (originalRawP851 S K) i j (K.read w):=by
  unfold originalRawWordBispinor851 bispinor
  split_ifs <;> simp [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    map_add,map_sub,map_smul,originalRawP_read851]

def OriginalU11RawFlux851.wordFlux:OriginalU11WordFlux851 (W:=V) S where
  read:=K.read
  graphDense:=K.graphDense
  P:=originalRawP851 S K
  Q:=originalRawQ851 S K
  bar:=originalRawBar851 S K
  pword:=K.p
  qword:=K.q
  bword:=K.bar
  pRead:=originalRawP_read851 S K
  qRead:=originalRawQ_read851 S K
  bRead:=originalRawBar_read851 S K
  pReg:=fun j=>originalRawWord_extendRegular851 S _ _ _ _ _
  qReg:=fun i=>originalRawWord_extendRegular851 S _ _ _ _ _
  bReg:=fun i=>originalRawWord_extendRegular851 S _ _ _ _ _
  adjWord:=K.adj
  mixedWord:=by intro i j w; rw [K.mixed,originalRawBispinor_read851]
  qqWord:=K.qq
  bbWord:=K.bb
  pqWord:=K.pq
  pbWord:=K.pb

def OriginalU11RawFlux851.physicalLower:Superalgebra S.resolution.smooth :=
  originalLowerPauli851 ((K.wordFlux S).superalgebra S)

#print axioms XuGap.NativeSchwartz.originalRawWord_imageRegular851
#print axioms XuGap.NativeSchwartz.originalRawWord_extend851
#print axioms XuGap.NativeSchwartz.originalRawWord_extendRead851
#print axioms XuGap.NativeSchwartz.originalRawWord_extendRegular851
#print axioms XuGap.NativeSchwartz.originalRawBispinor_read851
#print axioms XuGap.NativeSchwartz.OriginalU11RawFlux851.wordFlux
#print axioms XuGap.NativeSchwartz.OriginalU11RawFlux851.physicalLower
end XuGap.NativeSchwartz
