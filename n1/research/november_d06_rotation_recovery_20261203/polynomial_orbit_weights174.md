# R174: remove orbit suprema for actual polynomial link weights

D06 Issue #300 / PR #303, operator Renko6626, native ChatGPT Astra.
Original Wilson–Majorana, thermal AP / spatial P. Immutable parent
916dea17d4d69fc5301e27347208a7e4b4c6fd45, live main
2b5fac324031e287a958b5f57b8f269b08f19686, frozen D06
496b64b7c802cf87e13431a8b22630ea45a352a2. The beginning is a
new weighted finite-field estimate; it does not pay the full marked
R160 physical source or the tuned clipping ratio.

## 1. Short-arc polynomial estimate with polynomial degree cost

Fix all but one actual SU(2) link e, a real unit generator X with
unit adjoint angular speed, and its left orbit Φ_t. Suppose that the
scalar test p along every such orbit is a trigonometric polynomial
of degree ≤d in the **fundamental half-angle** t/2. For 0<h≤1/4,
\[
 \sup_{|t|\le h}|p(\Phi_tU)|
 \le \frac{C(d+1)^2}{h}\,e^{Cdh^2}
           \int_{-h}^h |p(\Phi_tU)|\,dt.                     \tag{1}
\]
Indeed set τ=tan(h/4) and x=tan(t/4)/τ. Multiplication by
(1+τ²x²)^d clears the tangent-half-angle denominators, leaving an
ordinary polynomial of degree ≤2d on [-1,1].
The weight ranges from 1 to e^(Cdh²), and dt/dx is comparable to h.
The ordinary Markov inequality gives \(\|Q'\|_\infty\le(2d)^2\|Q\|_\infty\).
For complex Q apply the real inequality to a scalar phase attaining
the desired absolute derivative. In an inward interval of length
c/(d+1)^2 about an absolute maximum, |Q| is at least half its
maximum, which gives its L∞ versus L¹ inequality and proves (1).
The same argument via a norming linear functional works for
a fixed-dimensional vector p. This costs no negative power of
u beyond the averaging already in the orbit estimate.

## 2. Actual weighted oriented Wilson link bound

Use the R173 notation G=D_{v,ℓ}, r=P/G, M_u sharp clip,
exp(-βE_W) original gauge weight, v≤u/4≤1/4 and h=u/4.
For any such polynomial multiplier p, now on an arbitrary
one-link held exterior,
\[
 \begin{split}
 \int dU_e\,e^{-\beta E_W}G\, |p\,\partial_X r|
 \le C_\ell (d+1)^2 e^{C(\beta u+d u^2)}
            \frac v{u^2}\int dU_e\,e^{-\beta E_W} M_u\, |p| .
 \end{split}                                                 \tag{2}
\]
Apply the bounded-spectator R173 estimate to |p| (bounded at
every fixed finite cutoff), and bound its short orbit supremum
by (1). In the resulting integrated average, shift U_e by Haar
multiplication. The action and sharp logweight vary by at most
Cβh and Ch/u, respectively, as in R173. This returns exactly
the sharp ensemble weighted L¹ of |p| at the same held exterior.
The proof uses neither a sharp derivative nor a sign condition
on P, and does not pause or change the original mass. Through
zeros it uses the already proved smooth signed r. With arbitrary
held spectator h(U_{≠e})≥0 the same inequality holds after
multiplying and integrating exterior Haar. In true signed units
divide by the original Z>0; the RHS then has precisely
\({\cal B}_u=Z_u^{sharp}/Z\) times the normalized clipped reading.
This does not establish a physically tuned \({\cal B}_u\).

## 3. Actual endpoint clover and polynomial mark (not the full heat)

In R158 §4 and the original E14 (4), the left-trivialized gauge
velocity at e=(x,μ) is the sum of ε(x) times the based clover
F_{νμ}(x) and ε(x+μ) times its other endpoint clover transported
by Ad(U_e), with the original endpoint factors. This is a fixed,
finite polynomial in fundamental SU(2) hops and their inverses.
For sides ≥3 each elementary leaf visits e at most once. Along
a left orbit its clover component has fundamental half-angle
degree ≤1; transport is degree ≤2. Thus degree ≤3 uniformly
before taking the scalar component in an invariant Lie basis.
One can sharpen to ≤1 for the component along *its own* X:
if a leaf at x+μ contains e, transport cyclically rebases that
same oriented elementary face at x, leaving degree ≤1,
and if it omits e, Ad(e^{tX}) drops on projection along X.
No estimate in (2) needs this optional sharpening.

A fixed Chebyshev log-mass reader from the compact R134/R163
family is a sum of closed adjoint Wilson words of length at most
its polynomial degree. Along a fundamental half-angle orbit
each traversal of e or e^-1 has degree ≤2. Hence its centered
gauge functional has degree ≤2R when the log polynomial degree
is R. The product of two fixed such mass readers times the gauge
velocity coefficient is valid in (2) with d≤4R+3. Their
centering constants do not alter the degree. This is a bound
for inserting those *gauge functionals* and the literal local
gauge part in the original AP/P normalized comparison; it is
not a critical physical matching of those mass operators.
The physically picked deep v=(log N)^2/N_min and u≈a on the
growing geometry have d u²=o(1) for polylogarithmic R and βu=o(1),
so the degree loss is only polynomial in β. A unit physically
scaled component uX costs B_u·O((d+1)^2 a log²N) times its
clipped weighted norm with no additional orbit maximum.

The actual R160 W_b(-A_t+I_0) differentiates a dense heat and
both centered sources on its separate strict all-AP law. Its
conditional projection densities and retained predictors are
not asserted to be trigonometric polynomials. The full global
sine profile is extensive, and summing (2) in absolute value
still charges the corresponding total link-weight norm.
We have not converted its held angular covariance into a
small polynomial-weight primitive, quantified a source-seam
transfer, or discarded the actual improved contacts. The
signed/current contact pieces beyond the gauge vector are
not paid by (2).

## 4. Exact two-slot gauge-flow orientation correction

The weighted polynomial bound applies directly to the
following actual finite zero-heat comparison, without
postulating a small divergence representation of arbitrary
angular data. Let ν_v be the smooth law with density wG/Z_v;
take literal endpoint-clover Y (with any fixed real profile)
and two fixed polynomial mass-gauge functionals F_1,F_2.
Put \(f_j=F_j-E_PF_j\), with the **true signed** centering
constants. Haar integration by parts in ν_v against r gives
\[
 \begin{split}
 & E_P\left[(\operatorname{div}_{\nu_v}Y)f_1 f_2
             +(YF_1)f_2+f_1(YF_2)\right]\\
 &\hspace{22mm}=-Z^{-1}\int wG\, f_1 f_2\,Y r .
 \end{split}                                                 \tag{3}
\]
This is the ordinary product divergence of \(Y f_1 f_2\);
it includes both gauge-motion contacts and is well-defined
at original Pfaffian zeros. In ν_v the analogous combination
vanishes exactly by Haar, also when its own means are used.
No inference about the physical renormalized Majorana
contact or heat derivative follows from this gauge identity.

Write Y in its fixed link Lie coordinate axes, so the
\(p_e\) for (2) are precisely components of Y times \(f_1 f_2\).
For Chebyshev reads of degree R their own-link degree is
≤4R+3. Thus (3) has true signed upper bound
\[
 C_\ell (d+1)^2 e^{C(\beta u+d u^2)}(v/u^2)\,
    {\cal B}_u \sum_{e,\alpha}
       E_{\mu_u}|Y_{e,\alpha} f_1 f_2|.
\]
One may first form any fixed linear combination of the
test products at the same Y and use the degree of that
combined weight, retaining cancellations inside it.
The estimate does not remove the outer extensive sum and
cannot be transferred to R160's full marked covariance
without the actual dense-heat and improved contact comparison.
