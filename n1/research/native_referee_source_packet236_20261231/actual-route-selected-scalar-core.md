# Actual physical scalar core for one chosen route and postgraph copy bank (source-only)

Companion to B1-ActualRouteRestrictedWick432, B1-ActualRouteLocalDecorationUnion432, B1-ActualRouteCompletePostGraphScalarPrice432. Original actual held selected vector in `ActualChronologicalFullSelectedVector432` defines exactly one originalFullSelectedActualPayload851 on actual geometry/owner values, rare guard and complete W. To instantiate chosen-route S_c, replace complete W by the numerical product below (no graph/trace resummation) and chosen slot product from previous code. This is source-only candidate from literal known types/identifiers; no native replay since environment unavailable.

```lean
import ActualChronologicalFullSelectedVector432
import ActualChronologicalPhysicalComponentActivity432

noncomputable section
namespace Step17Source.Occupied.Marked.ActualRoutePhysicalScalarCore432
open Step17Source.Occupied.HardTwo Paper.ActualAuthorGeneratedExteriorRead432
open OriginalActualCompletePathMatrix948
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualGeneratedComponentIntegrated851
  XuGap.ActualGeneratedOwnerData851 XuGap.ActualGeneratedOwnerModulus851
  XuGap.ActualSeedOwnerCardinality851 XuGap.ActualInnerUnionReserve851
  XuGap.ActualExteriorCoefficientRead851 NativeSchwartz
open Matrix
open scoped BigOperators

variable {ι γ κ χ:Type} [Fintype ι][DecidableEq ι][Fintype γ][Fintype κ][Fintype χ]
local notation "Z" => (ι→ℝ)

/-- Exactly the scalar of the actual selected complete vector, before W.
The same owner geometry/values, original rare representatives, ratio atoms,
and held score enter one term. Outside the actual event scalar is zero. -/
variable {Y Seed F B C K A H Fr De Tag Pr:Type}
 [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
 [Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C]
variable (G:ActualOwnerGeometry (Y:=Y) (Seed:=Seed) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H)
  (Fr:=Fr) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (V:ActualOwnerValues (Z:=Z) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H)
  (De:=De) (Tag:=Tag) (Pr:=Pr))

def actualRouteSelectedCore (β:ℂ)(ratio:γ→Z→ℂ)(score:Z→ℂ)
    (e:κ×χ↪ι)(R:ℝ)(z:Z):ℂ:=by
  classical
  exact if ∀j:κ,R^2≤∑k:χ,(z (e (j,k)))^2 then
    originalFullSelectedActualPayload851 G.sites G.r G.kind G.anchors
      (actualMandatoryValue G V β) G.frozen (actualFrozenValue V) ratio
      (fun _=>1) score z
    else 0

/-- Pointwise literal selected graph/trace path scalars. Graph/log paths
are from the fixed held families of the SAME physical chart. Lists must
be the numbered copy occurrences selected in its actual component,
obtained by filtering original selected bank (not new optional labels). -/
variable {M:ℕ+}
variable (Graph Log:ActualHeldPathFamily Z (Slot M) (Slot M))
abbrev GraphCopy := Σi:Slot M,Σj:Slot M,Graph.shape.Path i j
abbrev LogCopy := Σi:Slot M,Log.shape.Path i i

def actualRouteGraphCopyScalar (h:ℝ)(z:Z)(q:GraphCopy Graph):ℂ:=
  (h:ℂ)^2 * Graph.coeff z q.1 q.2.1 q.2.2

def actualRouteLogCopyScalar (z:Z)(q:LogCopy Log):ℂ:=
  Log.coeff z q.1 q.1 q.2

def actualRoutePostScalar (h:ℝ)(gs:List (GraphCopy Graph))(ls:List (LogCopy Log))
    (incidenceDivisor:ℂ)(z:Z):ℂ:=
  incidenceDivisor * (gs.map (actualRouteGraphCopyScalar Graph h z)).prod *
    (ls.map (actualRouteLogCopyScalar Log z)).prod

/-- Exact positive real comparison Gaussian density ratio. Use with the
same actual Q=y^-1 principal(C)^-1 and Reβ>0; no further denominator.
The branch is principal continuation from real positive β. -/
def actualRoutePrecisionQuad (Q:Matrix ι ι ℝ)(z:Z):ℝ:=
  ∑i,∑j,z i*Q i j*z j

def actualRouteComplexFactor (Q:Matrix ι ι ℝ)(β:ℂ)(z:Z):ℂ:=
  Complex.exp (((Fintype.card ι:ℂ)/2)*Complex.log (β/(β.re:ℂ)) -
    Complex.I*(β.im:ℂ)/2*(actualRoutePrecisionQuad Q z:ℂ))

/-- This scalar is integrated with the actual normalized REAL comparison
density, occupied reference and correlated instruction law. Input scalar
branch is the one literal raw/old/comparison occurrence branch before
summing across different support records; h^d is distributed to owner
slot fibers here when branch coefficients are PHYSICAL unweighted.
If prior bank already contains h-scaled coefficients, do not rescale. -/
def actualRoutePhysicalScalar
    (β:ℂ)(ratio:γ→Z→ℂ)(score:Z→ℂ)(e:κ×χ↪ι)(R:ℝ)
    (Q:Matrix ι ι ℝ)(h:ℝ)(localSlots:ℕ)
    (physicalInputBranch:Z→ℂ)
    (gs:List (GraphCopy Graph))(ls:List (LogCopy Log))(incidenceDivisor:ℂ)
    (z:Z):ℂ:=
  actualRouteComplexFactor Q β z *
    actualRouteSelectedCore G V β ratio score e R z *
    ((h:ℂ)^localSlots * physicalInputBranch z) *
    actualRoutePostScalar Graph Log h gs ls incidenceDivisor z

end Step17Source.Occupied.Marked.ActualRoutePhysicalScalarCore432
```

Exact binding obligations, all concrete:
* Q is NOT arbitrary precision: substitute actualHeldLocalPrecision of full physical Rows/Windows used principal covariance, y from same coupling reference, real comparison covariance y/Reβ C. actualRouteComplexFactor formula equals the ratio of normalized complex vs real Gaussian densities (determinant scaling det(βQ) = β^d detQ, principal β log; quadratic exponent −i Imβ z^TQz/2). On Reβ>0 phase norm unit, real part logarithm log(|β|/Reβ), norm=(|β|/Reβ)^{d/2}. If existing actual normalized complex density is already used as F, omit actualRouteComplexFactor; never double it. This is mathematically exact branch, native equality to existing density still needs proof.
* incidenceDivisor is literal actualLocalFirstExponentDivisor on chosen component and actual old/graph/log numbered copies; not additional factorial if using existing ActualSelectedConnectedTerm.incidenceWeight. gs/ls come from actual selected key bank filter, retain copy IDs separately even if path labels equal. Physical graph output list gb is concatenated literal ordered p_i,h_j pair for each gs entry, canonical global open list in companion source. Closed scalar log paths add no output letters.
* physicalInputBranch is exact chosen raw author whole-centered branch coefficient times chosen prior old exterior occurrence branch product times one chosen comparison Duhamel/CAR term coefficient. Use actual raw pre-CAR origin support and actual old input slot order; one branch of comparison reduction, not absolute signed coefficient sum across different path records. The actual scalar may depend on held local owner fields but path labels, coordinate support, and fixed target word do not. Every branch coefficient must retain its literal support. Global h^d input power splits across actual route owner fiber lengths exactly, and actual primitive pair coefficient already divides by h². No extra h in μ or λ.
* Structural live guard from actualRouteSelectedCore times numerical branch; use prior guarded per-path sup only when S_c≠0. Actual compatible W kernels globally bounded by clip and extension anyway, so no arraywise use of unprotected signed final W=0. C_c from companion actual joint ratio4/rare4/score2; actualRoutePhysicalScalar includes every required numeric factor one time, and only selected local graph/log copies. Actual outer reference/instruction law remains grouped and normalized (prior exact source). Different selected components have different used coordinate types and physical refs; scalar factor definition is specialized separately, not combined as a common measure.
* First hard field actual Ufine*, Q_h MID V*, compatible Vf vs raw Vcolumn distinct. β same physical fitted wave/coupling used source; no alternate law. Ordinary Gin,Iin actual prior stationary curvature rows, first zero. This exact scalar core still must be instantiated by actual complete chronological supplier, not a claim that current source record already constructs every S_c in Lean.

No native replay, no score.
Exact normalization/phase proof (source candidate extension):
```lean
theorem actualRouteComplexFactor_norm
    (Q:Matrix ι ι ℝ)(β:ℂ)(z:Z)(hβ:0<β.re):
    ‖actualRouteComplexFactor Q β z‖ =
      Real.exp ((Fintype.card ι:ℝ)/2 * Real.log (‖β‖/β.re)) := by
  rw [actualRouteComplexFactor,Complex.norm_exp]
  congr 1
  simp [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.log_re,
    norm_div,abs_of_pos hβ]
```
Explicit real part calculation: card/d factor real; Re log(β/Reβ)=log‖β/Reβ‖=log(‖β‖/Reβ), purely imaginary last factor since Q,z real. This identity can be supplied by existing exact normalized complex Gaussian phase lemma instead of re-proving in Lean. Reβ>0 ensures same principal branch and normalized real measure. Hence companion multiplier exp[9dim/(1+log y)^60] exactly. No compiler.