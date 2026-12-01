# Independent AI review: complete history Hessian and the finite-width test

Human operator: Li Botao. Reviewer: ChatGPT GPT-6 Astra Pro, coordinating
agent. Mathematical author reviewed: ChatGPT GPT-6 Astra Pro, separately
tasked quartic_reference_review. Date: 2026-11-24
(America/Los_Angeles). Issue 68, Wilson–Majorana C15 continuation.
This is internal AI review, not external human refereeing or formal
proof-assistant verification.

**Decision: accept the complete linear inverse estimate, exact
full-coordinate Rayleigh calculation, and evaluated normalized-kernel
correction at their stated scopes.** No depth-uniform nonlinear chart,
full finite-width spectral gap, local physical source theorem or C15
completion follows from these three reviewed core notes. The later
[full finite-width gap supplement](finite_width_history_gap.md) has its
own distinct [mathematical review](finite_width_gap_independent_review.md).

## 1. Reviewed identities and immutable inputs

| Reviewed file | Git blob |
|---|---|
| full_history_hessian.md | 7fefcf15ebb0215e77f2e655091c63d14645ae9a |
| sharp_history_rayleigh.md | c5fb49aadb08a490d962b98b4f1309c88b50bd61 |
| finite_width_slow_history.md | 1f701180970cf30c4d257d4d56a07c33d8278861 |
| verify_history_hessian.py | 367e801f8dafecc13da76b660738986ca7240079 |
| history_hessian_certificate.json | 3f65f1d2da48a992d27669f4c685777745d02c59 |

I read the complete three notes, the verifier and the complete contour
estimate in PR53's normalized_history_hessian.md, blob
08ca9cdd30a2344023b9245ffccded14507944ad. I also checked the one-step
1704 compact forest inequality and its classical limit in the reviewed
PR71 grouped_history_complement.md, blob
1a8c3ae8c26ab2b3ebcdd6bb74a28cb717da6775 at
9936bbf2469acf8295cfacbb925a3bef6c35e0a1.

The full independent-coordinate Hessian is the Hessian of the classical
action on an invertible nested-forest coordinate chart. Gauge-orbit
coordinates and the complete compact measures are retained separately.
An inverse is not asserted on redundant orbit directions. The earlier
curved relative-action comparison constant is not replaced by the new
flat-Hessian estimate. The final wording explicitly restricts every
center to a kernel-compatible flat history: the nested staircase lift or
a compatible full gauge transform, with all 81 paths equal to the
outgoing center at every transition. Equality of global holonomies alone
would not justify the Hessian formulas at independently mismatched layers.

## 2. Complete coercivity and the improved constants

The contour estimate uses exactly the preceding levels:

\[
 \|dA_i\|_2
 \le\|dA_0\|_2+\sqrt{24}
       \sum_{s=1}^{i}3^{-(i-s)}\|r_s\|_2 .
\]

The squared coefficient sum is exactly

\[
 1+24\sum_{s=1}^{i}9^{-(i-s)}
     =28-27\,9^{-i}.
\]

The outgoing residual is absent from the force sum on this line.
Adding its squared norm afterwards is therefore legitimate and gives
equation (4) without an extra factor two.

At a flat center the fundamental chord squared has Pauli coefficient
one quarter, whereas both Wilson energy and classical transition cost
have coefficient one half. Linearizing the complete compact forest
inequality therefore multiplies 1704 by two:

\[
 \|w_i\|_2^2
 \le3408(28-27\,9^{-i})\,w^THw.
\]

The sum is exactly

\[
 3408\sum_{i=0}^{j-1}(28-27\,9^{-i})
 =3408\left[28j-\frac{243}{8}(1-9^{-j})\right]
 <95424j .
\]

I checked the depth-one and depth-two constants, respectively 3408
and 88608. The same compact inequality and contour incidence argument
apply at arbitrary compatible flat holonomy, using unitary parallel
frames and original periodic multiplicities.

Pairing Hw=f with all of w and using the individual level estimates
gives the stated full blockwise inverse bound. Its mixed domain/range
consequence has the exact constant

\[
 \max_i\|(H^{-1}f)_i\|_2
 \le95424\sum_\ell\|f_\ell\|_2.
\]

The weighted-force version uses
\(\sum_{i=0}^{j-1}9^{i-j}=(1-9^{-j})/8\), giving 11928. These are
complete spatial square norms with different summability over levels.
They are not replacements for the physical rooted coefficient norm.

## 3. The slow history is a test of the full operator

I independently checked the direct-path mean and its longitudinal
connector term. For transverse and longitudinal amplitudes a,c and
local phase zeta, the actual map is

\[
 a\longmapsto a(1+\zeta+\zeta^2),\qquad
 c\longmapsto c(1+\zeta+\zeta^2)
  +\frac a3(1-\zeta^3)(1+\zeta+\zeta^2).
\]

The longitudinal term is retained. Its exact iterated expression and
the full root-of-unity sum imply that every terminal direction is zero.
Thus the history is an actual internal variation at fixed terminal
field, and every complete mean residual vanishes.

The two real Pauli components form the cosine/sine pair. Their
commutator at neighboring sites is nonzero, while the square of their
complex arithmetic representation is exactly their full real norm.
This arithmetic device does not omit the other coordinates of the
Hessian.

Using the actual increasing-coordinate forest and staircase subtraction,
the longitudinal amplitude cancels from each relative link. The complete
block sums give

\[
 \frac{\sum |w|^2}{\sum |dA|^2}
 =\frac{x^4-12x^3+48x^2-81x+126}{27}.
\]

I checked both separate direction sums in equation (8) of the companion
note. On \(0\le x\le3\), the derivative of the numerator is
\(4(x-2)^2(x-5)-1<0\). The exact endpoints are 14/3 and 8/3.

The level curvature ratio contains the fourth power of the sine ratio:
two powers come from the squared transverse amplitude and two from
the squared curl, with the four-dimensional cell count retained.
Monotonicity of sin(t)/t and the complete level sum therefore give

\[
 \frac3{14j}\le\frac{w^THw}{\|w\|_2^2}
            \le\frac{2\pi^4}{243j},
 \qquad
 \lim_{j\to\infty}j\frac{w^THw}{\|w\|_2^2}=\frac3{14}.
\]

At depth one the complete values are 27 and 72, with quotient 3/8.
The variational upper bound for the full smallest eigenvalue follows
without claiming that this vector is an eigenvector. The lower bound
on every compatible torus and the upper bound on this explicit sequence
are correctly distinguished.

An invertible similarity weighting preserves eigenvalues, so it
cannot remove this inverse growth in a single induced norm. The
different input/output norms in the positive theorem avoid that
incorrect implication.

## 4. The actual normalized-kernel correction on this history

The two nonzero path-variance sums are computed before taking any
mean-field or small-momentum limit. Their exact curvature-normalized
sum is

\[
 \frac{108+9x-39x^2+12x^3-x^4}{729}.
\]

Subtracting its lower numerator 27 gives the nonnegative factorization
stated in the note. The completed square in \((3-x)^2\) gives the
upper value 49/324. Thus its ratio is between 1/27 and 49/324.

At a common width, dividing the action by its common stiffness gives
the precise added form

\[
 w^TH_gw-w^THw
 =\kappa\sum_{i,e}\operatorname{Var}_r p_r(A_i).
\]

The original compact Haar measures remain intact. This differentiates
the normalized action at those fixed measures; a local-coordinate
Haar Jacobian is not absorbed into either Hessian. The positive
correction here is the one from the exact kernel Haar normalizer.
Unequal widths would retain their separate stiffness factors.

Combining the variance and relative-coordinate ratios gives

\[
 \frac{\kappa}{126}
 \le\frac{w^TH_gw-w^THw}{\|w\|_2^2}
 \le\frac{49\kappa}{864}.
\]

The depth-one value is exactly \(3/8+\kappa/72\), and the complete
finite-width quotient has the exact limit \(2\kappa/63\) at fixed
positive width. This shows that this particular classical witness
does not disprove a uniform finite-width gap. Its lower Rayleigh
bound is correctly not used as a lower bound for the smallest
eigenvalue.

The form comparison H_g no smaller than H does preserve the positive
inverse inequalities, by repeating their full energy-pairing proof.

## 5. Independently executed verification

I ran the final exact verifier and compared the stored certificate
before and after its execution, since this script regenerates its
receipt. The bytes match exactly:

    python3 -I -B next45_reference/verify_history_hessian.py

The run checked all 324 original path words with 3,564 edge occurrences,
all 324 fine link values, all 80 forest zeros, the 244 independent
nonforest slots, and all 486 plaquette curls. It verified the exact
relative-coordinate and path-variance Laurent-polynomial identities.
Cyclotomic reduction at depths one through six checked both complete
terminal amplitudes and the exact scale recurrence.

The code evaluates a specified two-color test vector on the full
coordinate geometry. It does not assemble the complete Hessian,
numerically find its spectrum, or certify the analytic all-depth
claim by finitely many depths. The final certificate makes this
distinction explicit. The analytic statements are proved by the
complete form and sum arguments above.

## 6. Accepted scope and remaining work

This is a substantial improvement of the flat internal linear estimate
and an exact diagnosis of its Euclidean depth loss. It also isolates
how the original normalized kernel changes the particular slow history.
All compact coordinates, holonomies and physical measures remain.

The missing nonlinear estimate must bound the actual residual in the
required level-summable and spatially rooted norm, preserve the actual
physical source radius, and identify the stationary branch with the
whole-fiber minimum uniformly in depth. A full finite-width spectral
lower bound is also not supplied by the evaluated witness; it is proved
separately in the later full-operator supplement and reviewed by a
different agent.

The separate intrinsic Majorana inverse in PR93 is a different operator;
this result does not identify it with the gauge Hessian. The physical
prefactor, complete generated interaction, signed source hierarchy and
critical trajectory remain independent obligations. All frozen C15
criteria and route scores remain unchanged.
