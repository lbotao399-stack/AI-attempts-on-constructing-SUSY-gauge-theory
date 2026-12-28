import XuGap.ActualNativeQuadratic
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S:JointSpectrum H) (e:ℕ→ℝ) (hp:∀ n,0<e n)
structure ActualDiagonalOp where
  F : ℕ→Module.End ℂ S.resolution.smooth
  degree : ℕ
  raw : ActualRawEq13 S e F degree
  cut : ∀ n (E:ℝ),0≤E→∀ x:S.resolution.smooth,
    S.cut (e n*E) (F n x)=(F n (originalSmoothCut S (e n*E) x):H)
variable {S e}
def ActualDiagonalOp.blocks (A:ActualDiagonalOp S e) :=
  actualDiagonalBlocks S e hp A.F A.degree A.raw
def ActualDiagonalOp.block (A:ActualDiagonalOp S e) (m:ℕ) :=
  nativeBoundedBlock S e (A.blocks hp) m m
variable (U:Ultrafilter ℕ)
def ActualDiagonalOp.rapid (A:ActualDiagonalOp S e) :=
  actualDiagonalRapid U S e hp A.F A.degree A.raw
abbrev ActualDiagonalOp.native (A:ActualDiagonalOp S e) :=
  (A.rapid hp U).linear (actualJointSpectrum U S e (fun n=>(hp n).le) hp).resolution

theorem ActualDiagonalOp.block_apply (A:ActualDiagonalOp S e) (m i:ℕ) (v:H) :
    (A.block hp m).data i v=(A.F i (originalSmoothCut S (e i*m) v):H) := by
  unfold ActualDiagonalOp.block ActualDiagonalOp.blocks nativeBoundedBlock actualDiagonalBlocks
  rw [actualOriginalNativeBlocks_apply,actualDiagonal_preserve_original S e A.F A.cut m i v]

theorem ActualDiagonalOp.block_product (A B:ActualDiagonalOp S e) (m i:ℕ) (v:H) :
    ((A.block hp m).data i*(B.block hp m).data i) v=
      ((A.F i*B.F i) (originalSmoothCut S (e i*m) v):H) := by
  rw [ContinuousLinearMap.mul_apply,A.block_apply hp,B.block_apply hp]
  have h:originalSmoothCut S (e i*m) (B.F i (originalSmoothCut S (e i*m) v))=
    B.F i (originalSmoothCut S (e i*m) v):=Subtype.ext (actualDiagonal_preserve_original S e B.F B.cut m i v)
  rw [h]
  rfl

theorem ActualDiagonalOp.quadratic (A B C D R:ActualDiagonalOp S e) (z w:ℂ)
    (h:∀ i, A.F i*B.F i+z • (C.F i*D.F i)=w • R.F i) :
    A.native hp U*B.native hp U+z • (C.native hp U*D.native hp U)=w • R.native hp U := by
  let T:=actualJointSpectrum U S e (fun n=>(hp n).le) hp
  apply actualRapidBandMap_quadratic_extension U S e hp T
  intro n x hx
  let m:=n+1
  have hfix:scaledCut U S e (fun n=>(hp n).le) m (Nat.cast_nonneg m) x=(x:Hilbert U S e (fun n=>(hp n).le)):=by
    have hh:=actualAuxCut_right_sandwich U S e (fun n=>(hp n).le) T
      (actualJointSpectrum_continuous U S e _ hp) n 1 (Nat.cast_nonneg n) (by norm_num) hp
    calc
      _ = scaledCut U S e _ m (Nat.cast_nonneg m) (T.cut n x):=by rw [hx]
      _ = _ := by simpa only [m,Nat.cast_add,Nat.cast_one,ContinuousLinearMap.mul_apply] using
        (DFunLike.congr_fun hh (x:Hilbert U S e (fun n=>(hp n).le))).trans hx
  have hh (a b:ActualDiagonalOp S e):
      (a.rapid hp U).value _ ((b.rapid hp U).linear _ x)=
        ((a.block hp m).limit U S e _*(b.block hp m).limit U S e _) x:=
    actualDiagonal_pair_core U S e hp a.F a.degree a.raw a.cut b.F b.degree b.raw b.cut m x hfix
  rw [hh A B,hh C D]
  unfold ActualDiagonalOp.rapid
  rw [actualDiagonal_core_exact U S e hp R.F R.degree R.raw R.cut m x hfix]
  have Hq:=actualNativeBounded_quadratic U S e hp (A.block hp m) (B.block hp m)
    (C.block hp m) (D.block hp m) (R.block hp m) z w (fun i=>by
      apply ContinuousLinearMap.ext
      intro v
      simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply]
      rw [A.block_product hp B,C.block_product hp D,R.block_apply hp]
      exact congrArg (fun E:Module.End ℂ S.resolution.smooth=>(E (originalSmoothCut S (e i*m) v):H)) (h i))
  exact DFunLike.congr_fun Hq (x:Hilbert U S e (fun n=>(hp n).le))

#print axioms XuGap.ActualUltraPreHilbert.ActualDiagonalOp.block_apply
#print axioms XuGap.ActualUltraPreHilbert.ActualDiagonalOp.block_product
#print axioms XuGap.ActualUltraPreHilbert.ActualDiagonalOp.quadratic
end ActualUltraPreHilbert
end XuGap
