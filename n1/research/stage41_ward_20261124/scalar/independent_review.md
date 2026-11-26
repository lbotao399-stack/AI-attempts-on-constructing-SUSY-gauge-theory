# Independent review of the complete stationary scalar remainder

24 November 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, agent /root/mass.
Author reviewed: ChatGPT, GPT-6 Astra Pro, agent /root/curved_scalar.
Issue 104; canonical input 510b290145227725715cff8cd36b0842652beb48.
This is a separately attributed internal AI mathematical and scope review,
not external human refereeing or formal proof certification.

## 1. Review decision and exact artifacts

**Accepted at its stated scalar scope.** The
[stationary action proof](stationary_action_remainder.md) establishes
the complete Schur complement, third-derivative identity, real total-energy
remainder, all-degree rooted coefficient bound, and full common-center
cut accounting under its inherited normalized-reference hypotheses.
Its positive width, fixed group length, bounded width ratio, fixed
cut/background parameters and explicit chart restrictions are necessary
parts of the result.

The proof correctly separates this stationary classical scalar action
from the full compact integral and from actual next-input membership.
It does not complete B08, C14 or C15 and supplies no additional milestone
point.

The reviewed file bytes have the following SHA-256 values:

| Artifact | SHA-256 |
| --- | --- |
| [stationary_action_remainder.md](stationary_action_remainder.md) | 7de47f0fb665ed4b851003ce76007a31d417827a2352b02672b24f8af59866e7 |
| [verify_stationary_action.py](verify_stationary_action.py) | 804c8ba7325b8902e5430d29fe7a3a1fe6a14e6b278e73345dc18750a3304112 |
| [stationary_action_certificate.json](stationary_action_certificate.json) | 843db1d05bcbb7996439a19b300b7b595771dcaa7307da28b6d83f44ba24daf7 |

I read the full proof and verifier, checked their inherited absolute
coefficient and inverse estimates in
[curved_grouped_cut_precision.md](../../stage45_curved_20261124/scalar/curved_grouped_cut_precision.md),
and independently ran the exact replay. Before this freeze I requested
one typographical correction in proof equation (31): the integral
differential now reads $[w,w,w]\,dt$. The author made that correction.
I did not alter the scientific proof.

## 2. Stationary derivatives and the full quadratic term

The intermediate stationarity equation is imposed on its entire field
list. Its first derivative gives exactly

\[
D u_*^{\rm cut}
=-(\mathcal A_{uu}^{\rm cut})^{-1}\mathcal A_{uz}^{\rm cut}.
\]

The complex inverse estimate uses the complete flat inverse followed
by the Neumann bound with ratio at most $1/4$. Thus its row and column
norms are both at most $4G_L/3$. The mixed Hessian has both norms at
most $M_2$. The Euclidean bound follows from their product, without a
coordinate-count factor.

Stationarity then yields the complete terminal Hessian

\[
D^2\mathcal A_*^{\rm cut}
=\mathcal A_{zz}^{\rm cut}
-\mathcal A_{zu}^{\rm cut}
 (\mathcal A_{uu}^{\rm cut})^{-1}\mathcal A_{uz}^{\rm cut}.
\]

In particular, the terminal-only term has not been omitted. No inverse
of this terminal Schur complement is used, and its null directions
remain present.

I separately reconstructed the third-derivative cancellation. Every
chain-rule term containing $D^2u_*^{\rm cut}$ is paired through the
full Hessian with a tangent vector $(Du_*^{\rm cut}z_i,z_i)$.
Differentiating intermediate stationarity makes that pairing zero.
The term containing $D^3u_*^{\rm cut}$ is multiplied by
$\mathcal A_u^{\rm cut}=0$. Therefore proof equation (10) keeps the
entire third derivative and does not replace the stationary field by
its linear part.

For the real energy estimate, symmetry of the full third-derivative
tensor and its fixed-index absolute sum imply

\[
|D^3\mathcal A^{\rm cut}[v,v,v]|
\le M_3\|v\|_\infty\|v\|_2^2.
\]

Indeed $|v_i v_j v_l|$ is bounded by
$\|v\|_\infty(v_i^2+v_j^2)/2$, and each resulting fixed-index sum is
bounded by $M_3$. The full lifted tangent vector is bounded by
$1+4G_LM_2/3$ in both norms. Taylor's integral has factor
$\frac12\int_0^1(1-t)^2dt=1/6$, giving exactly proof equation (13).
Its $\|z\|_2^2$ is the full terminal energy, including its possible
volume dependence. Physical substitution $z=g_{\max}Z$ and division
by $g_{\max}^2$ give exactly the factor $g_{\max}$ in equation (14).

## 3. All-degree coefficient argument

The all-degree conclusion needs the absolute coefficient budgets of
the inherited input, not just a bound on values of an analytic function.
The proof uses the stronger input correctly. The source's elementary
coefficient estimate bounds the complete second- and third-derivative
coefficient sums at every radius at most $s/2$, including original
support labels. The new composition radii lie inside that domain.

For a fixed cut and flat background, every inverse entry is retained.
Attaching its full coefficient to a shortest path between its two cell
endpoints gives the weighted row bound $G_L^{\rm loc}$. Each substituted
coefficient is attached to an input coordinate of the original vertex.
The union-diameter inequality in proof equation (16) therefore gives
the required multiplicativity of the coefficient weights.

This support convention describes terminal-angle propagation in the
fixed chart. It does **not** prove finite-support functional dependence
of an inverse entry on varying cut parameters or holonomies. The author
states that restriction explicitly; it is essential to this acceptance.

Write $\rho_L^{\rm loc}$ and $r_L^{\rm loc}$ for the actual smaller
radii in proof equation (18). The complete nonlinear intermediate
gradient has coefficient norm at most

\[
\frac{M_3}{2}(\rho_L^{\rm loc})^2,
\]

and intermediate Lipschitz constant at most $M_3\rho_L^{\rm loc}$.
There is no missing factor from adding two radii: the product-space
norm is the maximum of the intermediate coefficient norm and the
terminal-variable radius. The third-derivative budget already sums
every ordered derivative index, including all mixed terms.

After multiplication by the full flat inverse, the contraction constant
is at most $1/4$. Its explicit linear term has norm at most
$\rho_L^{\rm loc}/4$, and the complete nonlinear term has norm at most
$\rho_L^{\rm loc}/8$. Thus the map sends the ball into the ball of
radius $3\rho_L^{\rm loc}/8$.

For the sharper solution bound, the map's value at zero must include
the full $\mathcal A_u^{\rm cut}(0,z)$, not only its linear terminal
term. The proof does use that full value and bounds it with the complete
mixed Hessian by $G_L^{\rm loc}M_2r$. Summing the contraction gives

\[
\sup_\xi\|(u_*^{\rm cut})_\xi\|_{\theta/2,r}
\le \frac43G_L^{\rm loc}M_2r.
\]

The absolute summation space is complete. Evaluation of its fixed point
lies inside the inherited analytic uniqueness ball, so it is the
original stationary field. No finite Taylor degree replaces that
field in this argument.

### Rooted conversion and the coupling factor

The action is recovered by integrating its full terminal gradient
along $tz$. Every gradient term begins at degree one. The integration
factor is consequently at most $1/2$. The original whole atoms have
zero flat gradient individually, so this assertion does not require
discarding cancelling degree-zero labelled terms.

Every label contains its terminal-coordinate anchor. If a cell $X$
belongs to that label, then the loss from support exponent $\theta/2$
to $\theta/4$ supplies the factor
$e^{-(\theta/4)\operatorname{dist}(X,X_\xi)}$. Summing over all anchors
uses precisely twelve terminal components per cell. Hence the numerical
factor is $12/2=6$, multiplied by the complete four-dimensional
geometric sum. A count of the total number of cells never enters this
conversion.

The complete quadratic piece can be represented by the degree-two
part of that same labelled decomposition; it equals the full Schur
complement already proved. Subtracting it leaves every degree at least
three in the interaction. Changing radius from $r_L^{\rm loc}$ to $t$
therefore gives the exact factor $(t/r_L^{\rm loc})^3$. This proves
equation (27) with coefficient $6t^3/r_L^{\rm loc}$.

At $t=g_{\max}H$, division by $g_{\max}^2$ gives the stated all-degree
bound

\[
\frac{6g_{\max}H^3}{r_L^{\rm loc}}
\left(\frac{1+e^{-\theta/4}}{1-e^{-\theta/4}}\right)^4
M_2\left(1+\frac43G_L^{\rm loc}M_2\right).
\]

The input constants are independent of a common width rescaling at
fixed bounded ratio. The exact Schur complement itself can depend on
that rescaling and is retained. These facts justify the claimed
coupling-small classical remainder, while giving no identification of
that Schur complement with a prescribed next scalar reference.

## 4. Common-center scalar, force and displacement terms

At the uncut stationary center, the cut gradient $f$ need not vanish.
With $w=u_*^{\rm cut}-u_*$, the exact Taylor formula gives

\[
\begin{aligned}
\mathcal A_*-\mathcal A_*^{\rm cut}
={}&[\mathcal A-\mathcal A^{\rm cut}](u_*;z)
+\frac12 f^T(H^{\rm cut})^{-1}f\\
&-\frac12[w+(H^{\rm cut})^{-1}f]^TH^{\rm cut}
                 [w+(H^{\rm cut})^{-1}f]
-\mathcal R^{\rm cut}(w;z).
\end{aligned}
\]

All four displayed contributions and their signs agree with direct
completion of the quadratic square. The cubic remainder is the
complete integral, not its leading coefficient.

The mean intermediate Hessian along the segment remains at least
$\lambda_L I$. Its difference from the same flat Hessian obeys the
same Neumann bound. This gives both displacement bounds in equation
(33), even though the displacement itself need not have finite support.

Integrating the complete Hessian difference along the segment bounds
the gradient remainder by
$M_3\|w\|_\infty\|w\|_2/2$. Applying the inverse at the common center
gives equation (34). The completed-square correction is consequently
bounded by

\[
\frac{\Lambda_LM_3^2}{8\lambda_L^2}
\|w\|_\infty^2\|w\|_2^2.
\]

Adding the cubic remainder $M_3\|w\|_\infty\|w\|_2^2/6$ proves
equation (35) with its stated constants.

The force footprint remains the full deleted-atom footprint; a long
atom can make it the whole volume. The determinant ratio in equation
(36) compares Hessians at the **same** center. The proof does not
replace that valid comparison by a finite-rank comparison at two
different stationary fields. Equation (36) is an exact integral of
complete quadratic Taylor polynomials and is not asserted to equal
the compact physical integral.

## 5. Independently executed exact replay

I ran from the repository root:

    python3 -I -B n1/research/stage41_ward_20261124/scalar/verify_stationary_action.py

It exited successfully and regenerated the certificate with:

| Check actually executed | Count or degree |
| --- | ---: |
| Full stationary examples | 9 |
| Intermediate coordinates in each example | 12 |
| Terminal coordinates in each example | 12 |
| Vanishing stationarity coefficients, degrees zero through five | 648 |
| Common-center cut comparisons | 6 |
| Complete intermediate Hessian entries in each such comparison | 144 |
| Total such Hessian entries retained over those comparisons | 864 |
| Exact action and cut identities | Through degree 6 |
| Rational periodic geometric-sum cases | 24 |

The code uses exact fractions and the full compact SU(2) link
exponentials' stated jet coefficients. I checked its quaternion sign,
full first and second link derivatives, whole positive-atom cuts, and
full matrix solves. The finite example retains four intermediate and
four terminal links with all three Pauli coordinates on each.

The first case reproduced the quadratic and cubic stationary
coefficients

\[
\frac{29278}{46389},\qquad-\frac{286208}{6540849},
\]

and the positive quartic error from replacing the stationary field by
only its linear term,

\[
\frac{154946432}{19367453889}.
\]

The first half-cut comparison reproduced the deleted scalar and
force-square coefficients

\[
\frac{3740}{108241},\qquad\frac{1496}{108241},
\]

and the nonzero degree-six completed-displacement coefficient

\[
\frac{119355926008}{262044072049906125}.
\]

These finite jets check the executed algebra and accounting. They do
not verify an all-degree infinite-volume theorem by themselves and
are not substituted for the actual 81-path grouped reference.

## 6. Accepted boundary for downstream use

The following obligations remain outside this result: the full compact
and rough-history integral; Haar Jacobians and fluctuation determinants;
all Majorana and physical source factors; signed normalization;
the functional-support and coefficient estimates when frozen reference
parameters vary; matching the full quadratic action to the next reference;
and actual membership of every successive physical output.

In particular, applying the scalar bound to the terminal Ward theorem
requires a proved full density-and-source comparison. A small stationary
scalar remainder does not give its determinant, endpoint or derivative
margins. The proof preserves this distinction and its unchanged
milestone boundary.
