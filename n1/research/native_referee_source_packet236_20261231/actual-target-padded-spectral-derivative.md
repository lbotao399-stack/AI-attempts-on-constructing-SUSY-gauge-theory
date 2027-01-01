# Actual finite coordinate derivatives of the physical padded narrow read (source-only)

Pinned old spectral source cold2-step20-native/ActualPrePointSpectralMoments432.lean SHA a9f0f110e8c9abbd8968046129104650a4b5021b44cb0ccc0756d677a9baecac: `Spectral.actualResidualHasFDerivAt` for every actual finite list l of moment indices, `actualResidualDifferential` explicit five-term CLM, `actualResidualMomentNorm` factorial/positive gap, `actualResidualOperatorSmooth`. Conjugation source ActualPrePointTransportRows432.lean SHA d11ae2a113cf483696a12d75e929fcd9fbecad0baabea182c9442fe78983dd8c: exact bounded linear actualConjugateRow J, norm≤1, old lower↔broad actual isometry. ActualPrePointStrictSlabIntegral432.lean SHA d0a69c0a69109e7107ca11598b0f2e3ac584fc9e94cd5731c362c8958ee3bd09: actualTargetLeftParameter δ l x=(l−x3−δ,oldSpatial(pointEquiv.symm x)), right=(x3−r−δ,−oldSpatial(...)), bound/integrability. Exact target inverse frame in #2330 Reconstruction/AxiomsWords.lean pointEquiv = !₂[−y3,−y0,−y1,−y2], with actualOldSpatial(x)=x−x0 e0. All operators below on actual same selected broad H by J, not an independent spectrum.

Fix positive h=δ−e and actual bounded narrow B. Translation a on a profile supported in small cube is
Fδ(shift a g)=D_L(a) B D_R(a), with D_L(a)=J R(h−a3, oldSpatial(pointEquiv.symm a))J⁻¹, D_R(a)=J R(h+a3,−oldSpatial(pointEquiv.symm a))J⁻¹. Here R is the exact old spectral residual operator with empty moment list; actual same dense append proved previously. More generally allow arbitrary fixed l0,r0 moment lists for the two factors (for derivative induction). The target axis μ has exact old corresponding index j(μ)=0 if μ=3, μ+1 otherwise, and left symbol derivative coefficient c(μ)=1 if μ=3, +i otherwise. Indeed left temporal coefficient (−d) when d=−1 equals +1; left spatial old b=−e_{μ+1}, old exponent −i b_j p_j = +i p_{μ+1}. Right increment is NEGATIVE of left, so right coefficient −c(μ). This does not use bare U norm continuity. In all variables positive heat bound pays all derivatives.

Literal derivative recursion preserving occurrence order, with arbitrary fixed positive-gap target boundary maps z_L,z_R as above:
P([],u,v;x)=R_L(u;x) B R_R(v;x).
P(μ::w,u,v;x)=c(μ)[P(w,j(μ)::u,v;x)−P(w,u,j(μ)::v;x)].
Then d/dt P(w,u,v;x+t e_μ)|_{t=0}=P(w++[μ],u,v;x), not necessarily a front-cons definition without moment-permutation proof. Proof: base is product rule from old residual derivative, left positive/right negative coeff; cons w induction gives derivative of exact finite linear combination, and List.cons_append. This retains true repeated derivative occurrences. At zero and u=v=[], P is exact coordinate derivative of physical Fδ(shift a g), hence P of any fixed coordinate order = (−1)^length Fδ(∂^α g) by differentiation of literal shifted test, provided actual narrow test continuity C^r (already from CompletedNarrowSlab) and spare compact shift support. Converting to ∂^α test is by continuous linearity on fixed support and finite C^r differentiability of g translation; exact old source no unheated point field.

Norm: for z_L.time,z_R.time ≥τ>0, each old moment factor length a costs a!/τ^a, exact conjugation does not enlarge. A leaf has combined degree N=|w|+|u|+|v| and ||term||≤(N!)² τ^−N ||B|| (product factorial bound simpler than sharper N!, no need binomial identity). Recursion doubles count per input occurrence and |c|=1, so ||P||≤2^|w|(N!)² τ^−N ||B||. With ||B||≤C_e||g||_{C^r} and τ=h/2 on small translation cube, exact complete arbitrary fixed derivative `||Fδ(∂^αg)||≤Cαδ||g||C^r`. All constants finite and depend on fixed δ,α, actual label. No uniform arbitrary-order estimate claimed. This is the derivative premise now derived from existing exact old spectral moment donor.

## Native source candidate (uncompiled; filesystem read-only)
Use same actual source namespace. Exact variable names and existing functions verified from pins. Source below deliberately isolates the coordinate formula and finite derivative recursion. Define positive framed parameters directly for centered read ePad=h; this equals previous actualTargetLeftParameter with δ=0,l=h and right with r=−h; no point width is introduced here.

```lean
import ActualPrePointStrictSlabIntegral432
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add

namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open Paper GoT GoT.Theory Complex
open scoped Topology BigOperators
noncomputable section
variable {H1 H2 : Type}
 [NormedAddCommGroup H1] [InnerProductSpace ℂ H1] [CompleteSpace H1]
 [NormedAddCommGroup H2] [InnerProductSpace ℂ H2] [CompleteSpace H2]

def actualTargetAxisOld (i : Fin 4) : Fin 4 :=
  if i.val=3 then 0 else ⟨i.val+1,by omega⟩

def actualTargetAxisPhase (i : Fin 4) : ℂ :=
  if i.val=3 then 1 else I

def actualTargetAxisVec (i : Fin 4) : Paper.Space :=
  EuclideanSpace.single i (1:ℝ)

def actualTargetPaddedDirection (i : Fin 4) : ℝ×E4 :=
  if i.val=3 then (-1,0)
  else (0,-EuclideanSpace.single (actualTargetAxisOld i) (1:ℝ))

theorem actualTargetAxisPhaseNorm (i : Fin 4) :
    ‖actualTargetAxisPhase i‖=1 := by
  unfold actualTargetAxisPhase
  split <;> simp

theorem actualTargetLeftLine (h : ℝ) (x : Paper.Space) (i : Fin 4) (t : ℝ) :
    actualTargetLeftParameter 0 h (x+t•actualTargetAxisVec i)=
      actualTargetLeftParameter 0 h x+t•actualTargetPaddedDirection i := by
  apply Prod.ext
  · fin_cases i <;>
      simp [actualTargetLeftParameter,actualTargetAxisVec,actualTargetPaddedDirection] <;> ring
  · ext j
    fin_cases i <;> fin_cases j <;>
      simp [actualTargetLeftParameter,actualTargetAxisVec,actualTargetPaddedDirection,
        actualTargetAxisOld,actualOldSpatial,TargetReconstruction.Donor.pointEquiv] <;> ring

theorem actualTargetRightLine (h : ℝ) (x : Paper.Space) (i : Fin 4) (t : ℝ) :
    actualTargetRightParameter 0 (-h) (x+t•actualTargetAxisVec i)=
      actualTargetRightParameter 0 (-h) x+t•(-actualTargetPaddedDirection i) := by
  apply Prod.ext
  · fin_cases i <;>
      simp [actualTargetRightParameter,actualTargetAxisVec,actualTargetPaddedDirection] <;> ring
  · ext j
    fin_cases i <;> fin_cases j <;>
      simp [actualTargetRightParameter,actualTargetAxisVec,actualTargetPaddedDirection,
        actualTargetAxisOld,actualOldSpatial,TargetReconstruction.Donor.pointEquiv] <;> ring

theorem actualResidualDifferentialTargetAxis
    (U : PoincareRep H1) (κ : ℝ→GoT.Test)
    (u : List (Fin 4)) (z : ℝ×E4) (i : Fin 4) :
    Spectral.actualResidualDifferential U κ u z (actualTargetPaddedDirection i)=
      actualTargetAxisPhase i •
        Spectral.actualResidualOperator U κ (actualTargetAxisOld i::u) z := by
  fin_cases i <;> simp [actualTargetPaddedDirection,actualTargetAxisOld,
    actualTargetAxisPhase,Spectral.actualResidualDifferential,Spectral.actualDirectionCLM]

def actualPaddedMomentLeft (J : H1≃ₗᵢ[ℂ] H2) (U : PoincareRep H1)
    (κ : ℝ→GoT.Test) (h : ℝ) (u : List (Fin 4)) (x : Paper.Space) : BoundedRow H2 :=
  actualConjugateRow J (Spectral.actualResidualOperator U κ u
    (actualTargetLeftParameter 0 h x))

def actualPaddedMomentRight (J : H1≃ₗᵢ[ℂ] H2) (U : PoincareRep H1)
    (κ : ℝ→GoT.Test) (h : ℝ) (u : List (Fin 4)) (x : Paper.Space) : BoundedRow H2 :=
  actualConjugateRow J (Spectral.actualResidualOperator U κ u
    (actualTargetRightParameter 0 (-h) x))

theorem actualPaddedMomentLeftDerivative
    (J : H1≃ₗᵢ[ℂ] H2) (U : PoincareRep H1) (sp : U.SpectrumIn forwardCone)
    {κ : ℝ→GoT.Test} (hκ : Recon.IsHeat κ) (h : ℝ)
    (u : List (Fin 4)) (x : Paper.Space) (hx : 0<h-x 3) (i : Fin 4) :
    HasDerivAt (fun t : ℝ=>actualPaddedMomentLeft J U κ h u
      (x+t•actualTargetAxisVec i))
      (actualTargetAxisPhase i •
        actualPaddedMomentLeft J U κ h (actualTargetAxisOld i::u) x) 0 := by
  let z := actualTargetLeftParameter 0 h x
  let d := actualTargetPaddedDirection i
  have hz : 0<z.1 := by simpa [z,actualTargetLeftParameter] using hx
  have ha : HasDerivAt (fun t : ℝ=>z+t•d) d 0 :=
    (hasDerivAt_const 0 z).add ((hasDerivAt_id 0).smul_const d) |>.congr_deriv (by simp)
  have hd : HasDerivAt (fun t : ℝ=>Spectral.actualResidualOperator U κ u (z+t•d))
      (Spectral.actualResidualDifferential U κ u z d) 0 := by
    apply (Spectral.actualResidualHasFDerivAt U sp hκ u z hz).comp_hasDerivAt_of_eq 0 ha
    simp
  have hj := ((actualConjugateRow J).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  rw [show Spectral.actualResidualDifferential U κ u z d=
    actualTargetAxisPhase i • Spectral.actualResidualOperator U κ (actualTargetAxisOld i::u) z
      from actualResidualDifferentialTargetAxis U κ u z i] at hj
  simpa [actualPaddedMomentLeft,actualTargetLeftLine,Function.comp_def,z,d] using hj

-- Right proof is identical using actualTargetRightLine and derivative direction -d.
-- Use map_neg and actualResidualDifferentialTargetAxis to give -(phase • moment).

def actualPaddedDerivativeRow (J : H1≃ₗᵢ[ℂ] H2) (U : PoincareRep H1)
    (κ : ℝ→GoT.Test) (h : ℝ) (B : BoundedRow H2) :
    List (Fin 4)→List (Fin 4)→List (Fin 4)→Paper.Space→BoundedRow H2
  | [],u,v,x=>actualPaddedMomentLeft J U κ h u x*B*
    actualPaddedMomentRight J U κ h v x
  | i::w,u,v,x=>actualTargetAxisPhase i •
    (actualPaddedDerivativeRow J U κ h B w (actualTargetAxisOld i::u) v x -
     actualPaddedDerivativeRow J U κ h B w u (actualTargetAxisOld i::v) x)

theorem actualPaddedDerivativeAppend
    (J : H1≃ₗᵢ[ℂ] H2) (U : PoincareRep H1) (sp : U.SpectrumIn forwardCone)
    {κ : ℝ→GoT.Test} (hκ : Recon.IsHeat κ) (h : ℝ) (B : BoundedRow H2)
    (w u v : List (Fin 4)) (x : Paper.Space) (hxL : 0<h-x 3) (hxR : 0<h+x 3)
    (i : Fin 4) :
    HasDerivAt (fun t : ℝ=>actualPaddedDerivativeRow J U κ h B w u v
      (x+t•actualTargetAxisVec i))
      (actualPaddedDerivativeRow J U κ h B (w++[i]) u v x) 0 := by
  induction w generalizing u v with
  | nil =>
    have hL := actualPaddedMomentLeftDerivative J U sp hκ h u x hxL i
    have hR := actualPaddedMomentRightDerivative J U sp hκ h v x hxR i
    have hp := (hL.mul (hasDerivAt_const 0 B)).mul hR
    simpa [actualPaddedDerivativeRow,mul_sub,sub_mul,smul_sub,smul_mul_assoc,
      mul_smul_comm,sub_eq_add_neg] using hp
  | cons j w ih =>
    have h₁ := ih (actualTargetAxisOld j::u) v
    have h₂ := ih u (actualTargetAxisOld j::v)
    simpa only [actualPaddedDerivativeRow,List.cons_append] using
      (h₁.sub h₂).const_smul (actualTargetAxisPhase j)

end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
```
Candidate notation caveats: exact HasDerivAt.congr_deriv and comp_hasDerivAt_of_eq argument order to inspect on replay; the latter may be easier via explicit equality at t=0 and `convert ... using 1`. Product differentiation at 0 requires reducing x+0•axis=x explicitly in simpa. Derivative multiplication by complex constant under real differentiation uses IsScalarTower ℝ ℂ and existing HasDerivAt.const_smul. No formal PASS. Actual old source already has full spectral C∞ and all moment norm; the new finite recurrence is the complete mixed derivative thereof for this exact physical padded read. The next native leaf is norm induction (count 2^|w|), then physical shift differentiation in fixed compact C^r space using finite test derivatives; mathematically supplied exactly above.

### Surgical raw source corrections and explicit right derivative
Actual Mathlib Deriv/Comp.lean lines 395–399 verified exact signature `HasFDerivAt.comp_hasDerivAt_of_eq (hl) (hf) (hy : y=f x)`; omit erroneous explicit 0 argument in _of_eq application. For left proof use `have hd := (Spectral.actualResidualHasFDerivAt U sp hκ u z hz).comp_hasDerivAt_of_eq ha (by simp : z=z+(0:ℝ)•d)`, then `change HasDerivAt (fun t : ℝ=>Spectral.actualResidualOperator U κ u (z+t•d)) _ 0 at hd`. For actualTargetAxisOld use dependent `if hi : i.val=3 then 0 else ⟨i.val+1,by omega⟩` so else proof sees hi. Exact HasDerivAt.congr_deriv signature verified Deriv/Basic.lean 608. Explicit actual right derivative (insert before recursion theorem):
```lean
theorem actualPaddedMomentRightDerivative
    (J : H1≃ₗᵢ[ℂ] H2) (U : PoincareRep H1) (sp : U.SpectrumIn forwardCone)
    {κ : ℝ→GoT.Test} (hκ : Recon.IsHeat κ) (h : ℝ)
    (u : List (Fin 4)) (x : Paper.Space) (hx : 0<h+x 3) (i : Fin 4) :
    HasDerivAt (fun t : ℝ=>actualPaddedMomentRight J U κ h u
      (x+t•actualTargetAxisVec i))
      (-(actualTargetAxisPhase i •
        actualPaddedMomentRight J U κ h (actualTargetAxisOld i::u) x)) 0 := by
  let z := actualTargetRightParameter 0 (-h) x
  let d := actualTargetPaddedDirection i
  have hz : 0<z.1 := by
    simp [z,actualTargetRightParameter]
    linarith
  have ha : HasDerivAt (fun t : ℝ=>z+t•(-d)) (-d) 0 :=
    ((hasDerivAt_const 0 z).add ((hasDerivAt_id 0).smul_const (-d))).congr_deriv (by simp)
  have hd := (Spectral.actualResidualHasFDerivAt U sp hκ u z hz).comp_hasDerivAt_of_eq
    ha (by simp : z=z+(0:ℝ)•(-d))
  change HasDerivAt (fun t : ℝ=>Spectral.actualResidualOperator U κ u (z+t•(-d))) _ 0 at hd
  have hj := ((actualConjugateRow J).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  have he : Spectral.actualResidualDifferential U κ u z (-d)=
      -(actualTargetAxisPhase i • Spectral.actualResidualOperator U κ (actualTargetAxisOld i::u) z) := by
    rw [map_neg]
    exact congrArg Neg.neg (actualResidualDifferentialTargetAxis U κ u z i)
  rw [he] at hj
  simpa [actualPaddedMomentRight,actualTargetRightLine,Function.comp_def,z,d] using hj
```
If `simp[z,actualTargetRightParameter]` closes hz directly, remove extra linarith. For left/right conjugation, use explicit `have hj := ((actualConjugateRow J).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd` (signature actual Comp.lean omits x binder in display because implicit x in section, but exact prior usage passed x; inspect on compiler). If direct simpa fails derivative coercion, change derivative to `actualConjugateRow J (...)` and use map_smul/map_neg. Base recurrence should simplify x+0•single=x via `simp only [zero_smul,add_zero]` before scalar rearrangement; if ring simp does not gather phase, use explicit equality lemma (c•L)*B*R + L*B*(−c•R') = c•(L*B*R−L*B*R') via smul_mul_assoc, mul_smul_comm, smul_sub, mul_neg. This is an exact finite operator identity, no commutation of B and L/R. No compiler replay.

### Native finite norm recurrence leaf (same actual moment source)
The following source candidate is exact to the recursive derivative rows above; not replayed. Nat.factorial_le confirmed pinned Mathlib/Data/Nat/Factorial/Basic.lean line85. The proof uses a deliberately loose factorial square, only fixed α constants needed. All denominator powers count total rather than left+right independently doubled.
```lean
theorem actualConjugateRowNormLe (J : H1≃ₗᵢ[ℂ] H2) (A : BoundedRow H1) :
    ‖actualConjugateRow J A‖≤‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [actualConjugateRow_apply,J.norm_map,←J.symm.norm_map x]
  exact A.le_opNorm (J.symm x)

theorem actualPaddedMomentNorms (J : H1≃ₗᵢ[ℂ] H2) (U : PoincareRep H1)
    (sp : U.SpectrumIn forwardCone) {κ : ℝ→GoT.Test} (hκ : Recon.IsHeat κ)
    (h τ : ℝ) (hτ : 0<τ) (x : Paper.Space) (hxL : τ≤h-x 3) (hxR : τ≤h+x 3)
    (u : List (Fin 4)) :
    ‖actualPaddedMomentLeft J U κ h u x‖≤(u.length.factorial:ℝ)/τ^u.length ∧
    ‖actualPaddedMomentRight J U κ h u x‖≤(u.length.factorial:ℝ)/τ^u.length := by
  have one (z : ℝ×E4) (hz : τ≤z.1) :
      ‖actualConjugateRow J (Spectral.actualResidualOperator U κ u z)‖ ≤
        (u.length.factorial:ℝ)/τ^u.length := by
    refine (actualConjugateRowNormLe J _).trans ?_
    have hp : 0<z.1 := hτ.trans_le hz
    calc
      _ ≤ (u.length.factorial:ℝ)/z.1^u.length :=
        Spectral.actualResidualMomentNorm U sp hκ z.1 hp z.2 u
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (pow_pos hτ _)
        (pow_le_pow_left₀ hτ.le hz _)
  exact ⟨one _ (by simpa [actualTargetLeftParameter] using hxL),
    one _ (by simp [actualTargetRightParameter]; linarith)⟩

def actualPaddedDerivativeCap (τ : ℝ) (B : BoundedRow H2)
    (w u v : List (Fin 4)) : ℝ :=
  2^(w.length) * ((w.length+u.length+v.length).factorial:ℝ)^2 /
    τ^(w.length+u.length+v.length) * ‖B‖

theorem actualPaddedDerivativeNorm (J : H1≃ₗᵢ[ℂ] H2) (U : PoincareRep H1)
    (sp : U.SpectrumIn forwardCone) {κ : ℝ→GoT.Test} (hκ : Recon.IsHeat κ)
    (h τ : ℝ) (hτ : 0<τ) (x : Paper.Space) (hxL : τ≤h-x 3) (hxR : τ≤h+x 3)
    (B : BoundedRow H2) (w u v : List (Fin 4)) :
    ‖actualPaddedDerivativeRow J U κ h B w u v x‖≤actualPaddedDerivativeCap τ B w u v := by
  induction w generalizing u v with
  | nil =>
    have hL := (actualPaddedMomentNorms J U sp hκ h τ hτ x hxL hxR u).1
    have hR := (actualPaddedMomentNorms J U sp hκ h τ hτ x hxL hxR v).2
    let N := u.length+v.length
    have hu : (u.length.factorial:ℝ)≤(N.factorial:ℝ) := by
      exact_mod_cast Nat.factorial_le (show u.length≤N from by omega)
    have hv : (v.length.factorial:ℝ)≤(N.factorial:ℝ) := by
      exact_mod_cast Nat.factorial_le (show v.length≤N from by omega)
    calc
      _ ≤ ‖actualPaddedMomentLeft J U κ h u x‖*‖B‖*
        ‖actualPaddedMomentRight J U κ h v x‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ ((N.factorial:ℝ)/τ^u.length)*‖B‖*((N.factorial:ℝ)/τ^v.length) := by
        gcongr
        · exact hL.trans (div_le_div_of_nonneg_right hu (pow_pos hτ _).le)
        · exact hR.trans (div_le_div_of_nonneg_right hv (pow_pos hτ _).le)
      _ = _ := by
        simp only [actualPaddedDerivativeCap,List.length_nil,zero_add,pow_zero,one_mul]
        rw [pow_add]
        dsimp [N]
        field_simp [ne_of_gt hτ] <;> ring
  | cons i w ih =>
    have hL := ih (actualTargetAxisOld i::u) v
    have hR := ih u (actualTargetAxisOld i::v)
    have hcap : actualPaddedDerivativeCap τ B w (actualTargetAxisOld i::u) v+
      actualPaddedDerivativeCap τ B w u (actualTargetAxisOld i::v)=
      actualPaddedDerivativeCap τ B (i::w) u v := by
      unfold actualPaddedDerivativeCap
      simp only [List.length_cons]
      have he₁ : w.length+(u.length+1)+v.length=(w.length+1)+u.length+v.length := by omega
      have he₂ : w.length+u.length+(v.length+1)=(w.length+1)+u.length+v.length := by omega
      rw [he₁,he₂,pow_succ (2:ℝ) w.length]
      ring
    calc
      _ ≤ ‖actualPaddedDerivativeRow J U κ h B w (actualTargetAxisOld i::u) v x‖+
        ‖actualPaddedDerivativeRow J U κ h B w u (actualTargetAxisOld i::v) x‖ := by
        simpa only [actualPaddedDerivativeRow,norm_smul,actualTargetAxisPhaseNorm,one_mul]
          using norm_sub_le (actualPaddedDerivativeRow J U κ h B w (actualTargetAxisOld i::u) v x)
            (actualPaddedDerivativeRow J U κ h B w u (actualTargetAxisOld i::v) x)
      _ ≤ _ := by rw [←hcap]; exact add_le_add hL hR
```
Syntax caveats: base calc begins with definitional nil reduction; insert `change ‖L*B*R‖≤_` if unification needs it. Arithmetic N abbreviation may need `dsimp [N]` before pow_add. The `ring` after cap rewrite uses same division denominator as atom, no positivity assumption. Exact factorial source already verified. Complete derivative leaflet now consists of framed axis lines, residual differential, left/right derivative, occurrence-list recursion derivative append, and norm recursion. Actual test derivatives from norm continuity of fixed-support narrow insertion are next; no unheated field or new physical law.

U10 NARROW ACCEPT (06:44 UTC): exact inverse frame signs, left heat+P0 and spatial+iP_j, right opposite; occurrence list derivative append avoids unproved list commuting, two positive heat factors pay total N, factorial square and 2^|w| bound exact. Same fixed-support test-side (−1)^|w| sign, no unheated point. API caveats as named, no replay.

### Exact test-side derivative comparison (physical narrow insertion, no Fréchet test-space derivative theorem)
For fixed actual narrow test g and real coordinate direction e, fixed support cube has spare margin for shifts t e. Use ordinary scalar Taylor integral along line, valid for smooth Schwartz profiles:
  shift(t e)g−g+t D_e g = t² ∫_0^1 (1−s) shift(st e) D_e² g ds.
Differentiate in physical x up to r under this integral (compact s, all smooth derivatives uniformly bounded; finite FTOC dominated difference quotients). Actual Mathlib directional derivative is `LineDeriv.lineDerivOpCLM ℂ Paper.Test e`, explicit `SchwartzMap.lineDerivOp_apply_eq_fderiv` and `tsupport_lineDerivOp_subset` in Analysis/Distribution/SchwartzSpace/Deriv.lean. Norm of every D_x^j D_e² g ≤‖e‖² size_{r+2}g by two bounded linear evaluations of fderiv (Mathlib ContinuousLinearMap.iteratedFDeriv_comp_left; norm_iteratedFDeriv_fderiv in FTaylorSeries.lean). Thus literal Schwartz seminorm estimate
  size_r(shift(te)g−g+t D_e g) ≤ |t|² ‖e‖² size_{r+2}g /2.
One may drop /2 if native integration simpler. This is genuinely uniform all x for each fixed test, not assuming operator smoothness in test norm. No analytic-only higher derivative permutation theorem: Mathlib ContDiffAt.iteratedFDeriv_comp_perm requires ω rather than ∞, do NOT use. Either differentiate under compact s integral as above, or derive commutation of a fixed line derivative and each iteratedFDeriv inductively from ContDiffAt.isSymmSndFDerivAt (FDeriv/Symmetric.lean line532, finite differentiability sufficient), curried derivative formula and evaluation CLM. The direct integral avoids that additional symmetry API.

Now actual dense read proves equality and linearity of Fδ for *every* profile supported in common cube, including differences and shifted line derivatives (same support by tsupport_lineDerivOp_subset). Prior bounded Fδ map gives
||Fδ(shift(te)g)−Fδ(g)+tFδ(D_e g)|| ≤ Cδ |t|² ... .
Therefore HasDerivAt at t=0, derivative −Fδ(D_e g). At arbitrary compact interior a, replace g by shift(a)g; D_e commutes with translation by direct fderiv composition with x↦x−a, so derivative =−Fδ(shift(a)D_e g). Spectral recurrence from prior section gives P([μ],[],[];a) for this same physical Fδ(shift(a)g). By uniqueness, equality. For the full occurrence list w, prove P(w,[],[];a)=(−1)^|w| Fδ(shift(a)D_{w_last}…D_{w_first}g) inductively using derivative append. At each step identity holds on an open small translation cube, so differentiate equal functions on a neighborhood; no derivative outside allowed support. Derivative profiles remain compact in original support. This supplies exact bound of Fδ(∂^αg), using w with the fixed ordered coordinate occurrences in α. Ordinary mixed test derivatives commute for smooth scalar functions, or simply define primitive multi-index derivative in this fixed ordered convention; tensor identity already independent-coordinate order. No new point operand or arbitrary W continuity. Combined with previous primitive IBP note, this closes mathematical one-slot analytic density and ordered compact read on the same actual broad H. Native Taylor integral and operator equality syntax still unpaid.
