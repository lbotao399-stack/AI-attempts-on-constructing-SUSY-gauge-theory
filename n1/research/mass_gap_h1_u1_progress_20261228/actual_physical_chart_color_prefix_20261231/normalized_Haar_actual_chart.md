# Actual protected SU(2) Haar chart and held-score leaf (source math, uncompiled)

Exact physical pins: local d01-target-native/ActualFrameExpScalarAndChord432.lean, actualFrameExpQuat, actualFrameExpGroup, actualFrameSincSquareEval, actualFrameSincZero. The quaternion vector is (a2,a1,a0), in the actual i-Pauli convention, not half-Pauli. Native group is XuGap.ActualSU2HaarU01.SU2, with normalized Haar uniqueness haar_unique. Paper.Haar.haar is normalized Haar on literal Paper.SU2; ActualOwnerOriginalHeldHaar432.ownerSourceHaarPreserving uses the exact matrix identity equivalence. Existing compiled independent-rows117/OriginalActualHeldHaarScore432.lean supplies haarPrice, haarLog_derivative, actual_full_held_score but not the concrete physical j. No own compiler.

## 1. Haar pullback by a Euclidean cone, without assuming a sphere-measure API

Put s=Σ_c a_c², r=√s. The actual exp quaternion E(a)=(cos r, (sin r/r)(a2,a1,a0)), entire at zero. For 0<R<π/3, B_R={a:s<R²}, cap C_R={u: real(u00)>cos R}; E:B_R→C_R bijective (actual coordinate reverse order, positive q0 and sin strictly monotone here). Even without using the author's explicit inverse formula, this follows from cos strictly decreasing and preserved unit-vector direction. At a=0 unique E(0)=1.

Define normalized Euclidean four-ball direction measure μ = law of x/||x|| for x uniform on the unit ball in R⁴. Ignore x=0 (Lebesgue null). Identify the unit quaternion with actual native SU2 via unitQuat. Left multiplication by a fixed unit quaternion is a real linear isometry: multiplicativity of quaternion norm from the actual matrix product, or polarization of |qx|²=|x|², implies orthogonality. It preserves the uniform four-ball and commutes with direction; hence μ is a left invariant probability. Native haar_unique identifies it with actual native Haar, transported to Paper by ownerSourceHaarPreserving. No independence between individual colors.

Four-ball volume is π²/2: split x=(u,v) in R²×R², integrate disk area π(1−||u||²) against du; polar integral 2π²∫₀¹r(1−r²)dr=π²/2. This independent normalization avoids needing a pre-existing S³ surface measure definition.

On (0,1)×B_R use cone map F(ρ,a)=ρ E(a)∈R⁴ (the quaternion reversal permutation has absolute determinant1). It is a smooth injective coordinate map with image the punctured cone in the physical desired cap. For a=rn, r>0, dE radial ∂r=(-sin r,cos r Pn) unit norm, and for v⊥n, dE[v]=(0,(sin r/r)Pv), P the reversal of three colors. All these are perpendicular to E, and mutually orthogonal for orthogonal tangent inputs. Thus |det DF|=ρ³ (sin r/r)². At r=0 the derivative is E'(0)v=(0,Pv), and the same determinant limit holds exactly. No hidden factor 2: exp(iPauli·a), not exp(iPauli·a/2).

For arbitrary nonnegative measurable f on the cap, normalized four-ball change of variables yields
∫_{C_R} f(u)dHaar(u)
= (2/π²)∫_{B_R}∫₀¹ f(E(a)) ρ³ sinc(r)² dρ da
= ∫_{B_R} f(E(a)) j(a) da,
j(a) = sinc(√Σ a²)²/(2π²).
The origin, radial endpoint sphere and chart boundary do not affect this identity (zero four-dimensional volume, or direct restriction to the open cone). The identity extends to integrable real or complex f by linearity. This is an actual restricted global probability, NOT cap-conditioned to total mass1. Fixed left/right translation E(a)q does not change j: right Haar is Haar by compact normalization, or directly orthogonal multiplication on the four-ball. A fixed q held at the conditional argument causes no new link weight.

## 2. Exact fixed protected differential

Define S(s)=actualFrameSincSeries(s)=Σ_{n≥0}(-1)^n s^n/(2n+1)! on real s. Infinite radius, all termwise derivatives locally uniform. Use j(a)=S(s)^2/(2π²), so the formula does not divide by r. On 0≤r≤R<π/3, j≥(sin R/R)^2/(2π²)>0, also j≤1/(2π²). The lower bound is from monotonic sinc: sin r−r cos r=∫₀^r u sin u du≥0. All fixed derivatives of log j uniformly bounded on |a|≤R since S positive on a neighborhood; the same holds for j and 1/j. At raw held physical group link U and smooth moving predictor Ubar(τ), set a(τ)=log(U Ubar(τ)^−1) in actual protected branch, i.e. actual a2,a1,a0 order. For the derivative assume literal a has derivative a′ at τ0 (the separate physical log/predictor leaf supplies this); no derivative of selector/chart mask. Then s′=2 a·a′ and 
j′=4 j (S′(s)/S(s)) (a·a′),
−j′/j= −4 S′(s)/S(s) (a·a′)
= 2 (1−r cot r)/r² (a·a′) for r>0. At r=0 the coefficient has removable value 2/3 from S(0)=1, S′(0)=−1/6; actual first score then zero at a=0, not singular. Also |a·a′|≤R ||a′||, so score ≤C_R ||a′||; no inverse g in Haar derivative itself. For fixed labelled B, |∂_B log j(a(τ))|≤C_{R,|B|} Σ_{π partition B} ∏_{D∈π} ||∂_D a|| by finite composition chain rule. True velocity on protected fine link from actual held chart incurs t′/g only in held Z, not in j itself. All these bounds uniform in actual finite lattice cardinal; per-link product score sums genuine held distinct links only.

## 3. Exact measure switch for full held colors, no duplicate density

For each physical held link e, full three-color affine raw coordinate a_e=bar a_e+g Z_e, g=y^−1/2 fixed in this derivative. At fixed predictor/external chart, da_e=g³ dZ_e, Haar dU_e=j(a_e)g³ dZ_e (actual right translation of exp); hence dZ_e=g^−3 j(a_e)^−1 dU_e. For H true distinct held LINKS this gives g^−3|H|∏_e j(a_e)^−1; partial color restrictions are not a full Haar link and must not invent a Haar factor. Unheld Z unchanged. This multiplies the original normalized Gaussian and already registered base/conditional physical density ONCE; it is not a fresh soft bond or independent gauge law. Any original physical Haar bond weight remains in the registered energy/owner integration, and constant g powers and other original base factors remain in κ. One must not divide by cap mass or append an independent normalized bond. Actual selected used coordinates and hard held J may be nonidentical; J is exactly all active colors of H for this full-link switch, I is full used Gaussian marginal. Derivative of g^−3|H| is zero under fixed y. Derivative of actual ∏j^-1 is exactly the native haarPrice=−∑j′/j. Existing actual_full_held_score then combines it once with normalized determinant/precision/held velocity. Its parameter a=ζ/(2y) in the heldScore donor (which uses no extra half in qform); actual integrated Q=y^−1 C_I^-1 and β=ζ.

## 4. Native-compatible target theorem specification, not compiled

Use actualFrameExpGroup, native Haar and existing actual Haar equivalence. In an exact Lean module with open MeasureTheory, Set, Finset, define
```lean
noncomputable def actualProtectedHaar3 (a : Fin 3 → ℝ) : ℝ :=
  (2 * Real.pi^2)⁻¹ *
    (actualFrameSincSeries (∑ c, (a c)^2))^2

def actualProtectedLogBall (R : ℝ) : Set (Fin 3 → ℝ) :=
  { a | ∑ c, (a c)^2 < R^2 }

def actualProtectedGroupCap (R : ℝ) : Set SU2 :=
  { u | Real.cos R < (XuGap.ActualSU2HaarU01.mat u 0 0).re }

-- Physical measure equality: use actualFrameExpGroup, not a generic exp.
theorem actual_protected_haar_density (R : ℝ) (hR : 0 < R)
    (hR' : R < Real.pi/3) :
    Measure.map actualFrameExpGroup
      ((volume.restrict (actualProtectedLogBall R)).withDensity
        (fun a => ENNReal.ofReal (actualProtectedHaar3 a))) =
      XuGap.ActualSU2HaarU01.haar.restrict (actualProtectedGroupCap R)
-- proof: normalized 4-ball direction Haar via uniqueness; cone change of
-- variables, exact determinant and ball volume above, product Fubini.
```
The source needs actual quaternion real-linear representation and Mathlib.MeasureTheory.Function.Jacobian, actual Haar uniqueness and exact frame-exp evaluations; the mathematical proof does not assume Haar chart density. Native target for the scalar derivative is a separate compact leaf:
```lean
theorem actual_protected_haar_hasDerivAt
    {a : ℝ → Fin 3 → ℝ} {a' : Fin 3 → ℝ} {t : ℝ}
    (ha : ∀ c, HasDerivAt (fun τ => a τ c) (a' c) t)
    (hcap : ∑ c, (a t c)^2 < (Real.pi/3)^2) :
    HasDerivAt (fun τ => actualProtectedHaar3 (a τ))
      (4 * actualProtectedHaar3 (a t) *
        deriv actualFrameSincSeries (∑ c, (a t c)^2) /
          actualFrameSincSeries (∑ c, (a t c)^2) *
        (∑ c, a t c * a' c)) t
-- exact finite sum of sq derivatives, composition of entire series,
-- positivity, division algebra.
```
For a directly replayable first subleaf can state and prove the same result with hS : HasDerivAt actualFrameSincSeries Sdot s and hpos : 0 < actualFrameSincSeries s, then fill hS from original entire-series convergence and hpos from actualFrameSincSquareEval + Real.sin_pos. This does not itself certify the Haar measure equality. Use original actual_full_held_score with j h τ=actualProtectedHaar3(a_h τ), j' from derivative above, hpos from actual cap; no change to existing physical charge/score receiver.

Scope: this is complete mathematical concrete chart density plus fixed-order protected score source. Native syntax/proof not replayed, original physical moving predictor/held log derivatives and all-owner normalized T12 source remain separate; no general T12 closure, no claim across cut boundaries. 
