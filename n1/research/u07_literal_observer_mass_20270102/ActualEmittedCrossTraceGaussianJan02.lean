import ActualEmittedTraceWindowLocalJan02
import ActualChronologicalPhysicalHeldChart432
import OriginalMarkedComplexReindex944

/-! Same actual physical trace coordinates in different outer
selected completions. The common coordinate equivalence is
constructed from the injective literal location and equal
physical image, not chosen by cardinality. The original signed
Gaussian precision is transported as inverse of its covariance.
Source candidate on actual original Windows and density. -/
namespace Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 Matrix MeasureTheory
open scoped BigOperators Matrix
noncomputable section
variable {I J G R:Type*}[Fintype I][Fintype J][DecidableEq I][DecidableEq J]
  [DecidableEq G][Fintype R]
variable (w:Windows I G)(v:Windows J G)(A A':Rows G R)
variable (himage:Set.range w.loc=Set.range v.loc)

/-- Literal physical trace coordinate equivalence, unique from
the original location embeddings. No outside active coordinate
is included, and no coordinate may be omitted or repeated. -/
def actualCrossTraceCoordinateEquivJan02:I≃J:=Equiv.ofBijective
  (fun i=>Classical.choose (show w.loc i∈Set.range v.loc from himage ▸ Set.mem_range_self i))
  (by
    constructor
    · intro i j h
      apply w.loc.injective
      calc
        w.loc i=v.loc (Classical.choose (show w.loc i∈Set.range v.loc from
          himage ▸ Set.mem_range_self i)):=(Classical.choose_spec
          (show w.loc i∈Set.range v.loc from himage ▸ Set.mem_range_self i)).symm
        _=v.loc (Classical.choose (show w.loc j∈Set.range v.loc from
          himage ▸ Set.mem_range_self j)):=congrArg v.loc h
        _=w.loc j:=Classical.choose_spec _
    · intro j
      have hj:v.loc j∈Set.range w.loc:=himage.symm ▸ Set.mem_range_self j
      obtain ⟨i,hi⟩:=hj
      refine ⟨i,v.loc.injective ?_⟩
      exact (Classical.choose_spec (show w.loc i∈Set.range v.loc from
        himage ▸ Set.mem_range_self i)).trans hi)

local notation "e" => actualCrossTraceCoordinateEquivJan02 w v himage
theorem actualCrossTraceCoordinateAtJan02(i:I):v.loc (e i)=w.loc i:=
  Classical.choose_spec (show w.loc i∈Set.range v.loc from himage ▸ Set.mem_range_self i)

/-- Reindex outputs only, preserving full own-window active
mask, patch, Gram source and true own-window inverse. -/
def actualCrossTraceOutputWindowJan02 (t:J≃I):Windows J G where
  loc:=t.toEmbedding.trans w.loc
  active:=w.active
  patch:=fun i=>w.patch (t i)
  center:=fun i=>w.center (t i)
  live:=fun i=>w.live (t i)

theorem actualCrossTraceReindexedCovJan02(t:J≃I):
    (actualCrossTraceOutputWindowJan02 w t).cov A=(w.cov A).submatrix t t:=by
  ext i j
  rfl

theorem actualCrossTraceReindexedMeanJan02(t:J≃I)(i:J):
    (actualCrossTraceOutputWindowJan02 w t).mean A i=w.mean A (t i):=rfl

/-- Different surrounding active sets, same true window on each
physical output coordinate and same actual incident signed-row
data (outside incident rows identically zero). -/
theorem actualCrossTraceWindowsCovJan02
    (hpatch:∀i,w.patch i=v.patch (e i))
    (hm:∀i x,x∈w.patch i→(x∈w.active↔x∈v.active))
    (hL:∀i x,x∈w.patch i→∀r,A.L r x=A'.L r x):
    w.cov A=(v.cov A').submatrix e e:=by
  let v0:=actualCrossTraceOutputWindowJan02 v e
  have hl:v0.loc=w.loc:=by
    ext i
    exact actualCrossTraceCoordinateAtJan02 w v himage i
  have hp:v0.patch=w.patch:=by funext i; exact (hpatch i).symm
  -- Both actual windows can be rewritten to the same literal
  -- physical loc and full original patch; no other structure
  -- is replaced and proof fields are proof irrelevant.
  have hv:v0=actualEmittedPhysicalTraceWindowsJan02 w.loc v.active w.patch
      w.center (fun i=>by rw [←hl];exact v0.live i):=by
    cases v0
    cases hl
    cases hp
    rfl
  have hw:w=actualEmittedPhysicalTraceWindowsJan02 w.loc w.active w.patch w.center w.live:=by
    cases w;rfl
  rw [←actualCrossTraceReindexedCovJan02 v A' e,hv,hw]
  exact actualEmittedTraceCovarianceLocalJan02 w.loc w.patch w.center w.active v.active
    w.live (fun i=>by rw [←hl];exact v0.live i) A A' hm hL

/-- The same actual complete own-window source gives the
mean, with no claim about unrelated off-window f rows. -/
theorem actualCrossTraceWindowsMeanJan02
    (hpatch:∀i,w.patch i=v.patch (e i))
    (hm:∀i x,x∈w.patch i→(x∈w.active↔x∈v.active))
    (hL:∀i x,x∈w.patch i→∀r,A.L r x=A'.L r x)
    (hf:∀i r,A.f r=A'.f r ∨ ∀x∈w.patch i,A.L r x=0)
    (i:I):
    w.mean A i=v.mean A' (e i):=by
  let v0:=actualCrossTraceOutputWindowJan02 v e
  have hl:v0.loc=w.loc:=by
    ext i
    exact actualCrossTraceCoordinateAtJan02 w v himage i
  have hp:v0.patch=w.patch:=by funext i; exact (hpatch i).symm
  have hv:v0=actualEmittedPhysicalTraceWindowsJan02 w.loc v.active w.patch
      w.center (fun i=>by rw [←hl];exact v0.live i):=by
    cases v0
    cases hl
    cases hp
    rfl
  have hw:w=actualEmittedPhysicalTraceWindowsJan02 w.loc w.active w.patch w.center w.live:=by
    cases w;rfl
  rw [←actualCrossTraceReindexedMeanJan02 v A' e i,hv,hw]
  exact actualEmittedTraceMeanLocalJan02 w.loc w.patch w.center w.active v.active
    w.live (fun i=>by rw [←hl];exact v0.live i) A A' i (hm i) (hL i) (hf i)

/-- Exact inverse of matching principal covariance under the
same physical coordinate permutation. Derive via inverse
uniqueness, not a deletion of rows from a full inverse. -/
theorem actualCrossTracePrecisionJan02(C:Matrix I I ℝ)(D:Matrix J J ℝ)
    (hC:C.PosDef)(hD:D.PosDef)(hCD:C=D.submatrix e e)(y:ℝ):
    y⁻¹•C⁻¹=(y⁻¹•D⁻¹).submatrix e e:=by
  have hprod:((D⁻¹).submatrix e e)*C=1:=by
    rw [hCD,Matrix.submatrix_mul_equiv,Matrix.nonsing_inv_mul _ hD.det_pos.ne'.isUnit,
      Matrix.submatrix_one_equiv]
  have hx:(D⁻¹).submatrix e e=C⁻¹:=by
    calc
      _=((D⁻¹).submatrix e e)*1:=by simp
      _=((D⁻¹).submatrix e e)*(C*C⁻¹):=by rw [Matrix.mul_nonsing_inv _ hC.det_pos.ne'.isUnit]
      _=(((D⁻¹).submatrix e e)*C)*C⁻¹:=by rw [Matrix.mul_assoc]
      _=C⁻¹:=by rw [hprod,one_mul]
  ext i j
  simp only [Matrix.smul_apply,Matrix.submatrix_apply,smul_eq_mul]
  rw [←hx]
  rfl

/-- Exact same original signed normalized trace density
and actual complete coefficient on common real coordinates.
The constant beta is the shared stage fit; no new density. -/
theorem actualCrossTraceIntegralJan02(Q:Matrix I I ℝ)(Q':Matrix J J ℝ)
    (hQ:Q'.PosDef)(hEq:Q=Q'.submatrix e e)(β:ℂ)(hβ:0<β.re)
    (f:(I→ℝ)→ℂ)(f':(J→ℝ)→ℂ)
    (hf:∀z,f z=f' (z∘e.symm)):
    (∫z:I→ℝ,f z*actualComplexDensity Q β z)=
      ∫z:J→ℝ,f' z*actualComplexDensity Q' β z:=by
  let T:=Equiv.piCongrLeft (fun _ : J=>ℝ) e
  have hT:(∀z:I→ℝ,T z=z∘e.symm):=by
    intro z
    funext j
    simp [T,Equiv.piCongrLeft_apply_eq_cast,Function.comp_def]
  have hP:=volume_measurePreserving_piCongrLeft (fun _ : J=>ℝ) e
  have hi:=hP.integral_comp' (fun z:J→ℝ=>f' z*actualComplexDensity Q' β z)
  rw [←hi]
  apply integral_congr_ae
  filter_upwards with z
  rw [hf,hEq,←actualComplexDensityReindex Q' hQ e β hβ z]
  simp [T,hT]

theorem actualCrossTraceWindowIntegralJan02
    (hpatch:∀i,w.patch i=v.patch (e i))
    (hm:∀i x,x∈w.patch i→(x∈w.active↔x∈v.active))
    (hL:∀i x,x∈w.patch i→∀r,A.L r x=A'.L r x)
    (hC:(w.cov A).PosDef)(hD:(v.cov A').PosDef)(y:ℝ)(hy:0<y)(β:ℂ)(hβ:0<β.re)
    (f:(I→ℝ)→ℂ)(f':(J→ℝ)→ℂ)
    (hf:∀z,f z=f' (z∘e.symm)):
    (∫z:I→ℝ,f z*actualComplexDensity (y⁻¹•(w.cov A)⁻¹) β z)=
      ∫z:J→ℝ,f' z*actualComplexDensity (y⁻¹•(v.cov A')⁻¹) β z:=by
  have hcv:=actualCrossTraceWindowsCovJan02 w v A A' himage hpatch hm hL
  have hp:=actualCrossTracePrecisionJan02 w v himage (w.cov A) (v.cov A') hC hD hcv y
  exact actualCrossTraceIntegralJan02 w v himage _ _ (hD.inv.smul (inv_pos.mpr hy)) hp β hβ f f' hf

end
end Step17Source.Occupied.HardTwo
