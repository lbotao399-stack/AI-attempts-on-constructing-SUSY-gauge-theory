# A complete scalar certificate for the original physical Ward mass

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro, `/root`.
27 November 2026, America/Los_Angeles. Issue 149, task `cliff40-15`,
original Wilson–Majorana route, PR 166. Exact input:
`df6f09e3ff32dc5a3ad2d36af0fcc7d59beba6c5`.

**Bounded result; no actual tuned-mass existence or additional credit.**
This note eliminates the two auxiliary graph coordinates from the previous
certified search. Its search halts precisely when the supplied strict
physical-mass target has a witness. It does not prove that such a witness
exists. The prior graph search already has conditional existence-completeness;
this scalar formulation does not complete an additional acceptance clause.

The original current, mass prescription, full numerator calibration and
complete conditioning theorem are pinned in
[source_registry.json](source_registry.json). Their full physical sources,
every clover leaf, thermal sign, spinor output and independent history are
retained. The new [common-zero calculation](original_ward_common_zero_geometry.md)
describes precisely what happens at the excluded determinant zeros.

## 1. The unchanged physical domain and exact inequality

Keep the admitted integer cutoff, the original separation and the prescribed
coupling of the completed conditioning theorem:

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
-1/2592\le m\le1/2592,\qquad
g_N^2=1/\log N,\quad \beta_N=4\log N.
\tag{1}
\]

Here the choice of the already admitted fixed coupling constant is one;
there is no cutoff-dependent weakening of that constant. The original raw
amplitudes and their original independent products are

\[
P=\widehat s_2\widehat\tau_1-\widehat s_1\widehat\tau_2,
\qquad
\widehat\delta=\widehat c_1\widehat\tau_2
              -\widehat c_2\widehat\tau_1,
\qquad
\mathfrak m_{\rm original}=P/\widehat\delta.
\tag{2}
\]

All amplitudes in (2) are real at real arguments. Their original signed
partition is strictly positive on (1), by the pinned complete conditioning
theorem. For every supplied positive rational precision \(\eta\),

\[
\boxed{
\widehat\delta\ne0\ \hbox{ and }\
N|\mathfrak m_{\rm original}|<\eta
\quad\Longleftrightarrow\quad
P^2-(\eta/N)^2\widehat\delta^{\,2}<0.
}
\tag{3}
\]

The forward implication follows by multiplying the squared strict quotient
inequality by the positive number \(\widehat\delta^{\,2}\). Conversely,
at \(\widehat\delta=0\) the right side is \(P^2\ge0\); thus its strict
negativity itself proves the original denominator nonzero, and division is
then legitimate. No chosen denominator threshold and no replacement mass
appear in (3).

The exact mass degrees already proved in the pinned numerator calibration
give the additional immediate identity

\[
\deg_m\big(P^2-(\eta/N)^2\widehat\delta^{\,2}\big)
=24N^4-4N/3,
\tag{4}
\]

\[
\begin{aligned}
&[m^{24N^4-4N/3}]
  \big(P^2-(\eta/N)^2\widehat\delta^{\,2}\big)\\
&\quad=\big([m^{12N^4-2N/3}]P\big)^2\\
&\quad\ge
\frac{82944\exp(-96\beta N^4)}
     {(10816\beta^2)^{4N/3}}>0.
\end{aligned}
\tag{5}
\]

Indeed \(\deg_m\widehat\delta=12N^4-2N/3-1\), so its squared term is
two degrees lower. The square brackets in (5) mean the coefficient of the
displayed bare-mass power. Equations (4)–(5) neither force a real zero nor
give a negative value in the physical cap.

## 2. Complete, rationally certified evaluation at the original coupling

Use the exact original unweighted gauge polynomials for the six raw
amplitudes in (2), as constructed by the complete signed Pfaffian/Berezin
calculation in the pinned conditioning theorem. Every source minor is its
complete coefficient in the full source polynomial. The kernel strata
require no inverse Majorana matrix. The all-link normalized Haar moments,
including all odd-exponent zeros, are those of that theorem. No finite
subset of gauge histories or sources replaces the original integral.

As in that theorem, let \(M\ge1\) be the explicitly calculated rational
maximum of the sums of absolute real and imaginary coefficients of these
six unweighted polynomials. Its role is only a certified coefficient bound.
For real \(|m|\le1\), \(4\le\beta\le4N\),

\[
|\widehat c_i|,|\widehat s_i|,|\widehat\tau_i|\le M,
\qquad |P|,|\widehat\delta|\le2M^2.
\tag{6}
\]

The canonical currents in (2) have no explicit beta coefficient; the gauge
weight is the complete original exponential. Since
\(0\le S_W/4\le12N^4\), differentiation of that weight gives

\[
|\partial_\beta\widehat c_i|,
|\partial_\beta\widehat s_i|,
|\partial_\beta\widehat\tau_i|\le12N^4M.
\tag{7}
\]

For a nonnegative integer Taylor order \(R\), the integrated Taylor
polynomial at a rational beta has uniform raw-amplitude error at most

\[
M\frac{(48N^5)^{R+1}}{(R+1)!}.
\tag{8}
\]

This is the Lagrange-remainder bound for the original exponential on a
nonnegative real argument. All omitted orders are enclosed; the physical
action is unchanged. The finite Taylor polynomial times the complete
unweighted Pfaffian polynomial is integrated exactly over every original
Haar link. Its output is a rational polynomial in the original bare mass.

The precise logarithmic coupling is enclosed by the already established
rational series, written here without introducing a new coupling:

\[
\begin{aligned}
0<&\log N-
2\sum_{j=0}^{R}\frac{((N-1)/(N+1))^{2j+1}}{2j+1}\\
\le&\frac{2((N-1)/(N+1))^{2R+3}}
{(2R+3)(1-((N-1)/(N+1))^2)}.
\end{aligned}
\tag{9}
\]

The nonnegative series has its strictly positive tail for \(N>1\).
Its lower sum and the displayed tail give rational lower and upper
endpoints for \(\beta_N\) after multiplication by four. Intersect with
\([4,4N]\), which contains \(4\log N\) for every admitted \(N\), and
take the rational midpoint. Successively increasing the series order
shrinks this interval to the exact original coupling. The midpoint is an
evaluation argument with a certified input error, not a changed physical
coupling.

At a stage with requested raw error \(\epsilon=2^{-k}\), \(k\ge1\),
choose the least order in (8) with its right side at most
\(\epsilon/2\), and the least order in (9) with beta-interval width at
most \(\epsilon/(12N^4M)\). The error from (7) times the midpoint distance
is at most \(\epsilon/2\). Both order searches terminate. Thus the real
parts of the six integrated rational polynomials each enclose the exact
raw amplitude at \(\beta_N\) with error at most \(\epsilon\), uniformly
throughout the original mass cap.

Each determinant in (2) is formed from the separately integrated
amplitudes. A product of two approximations with individual error
\(\epsilon\) has error at most \(2M\epsilon+\epsilon^2\).
There are two products in each determinant, so

\[
\text{error in }P,\ \text{error in }\widehat\delta
\le4M\epsilon+2\epsilon^2\le6M\epsilon.
\tag{10}
\]

Using (6), the error in the scalar expression of (3) is at most

\[
\boxed{
\big(1+(\eta/N)^2\big)
6M\epsilon\big(4M^2+6M\epsilon\big).
}
\tag{11}
\]

For each squared term, this follows from
\(|\text{approximation}^2-\text{exact value}^2|
\le(6M\epsilon)(4M^2+6M\epsilon)\).
This includes every independent-product error. Taking an expectation of a
product on a single gauge history would not compute (2) and is not used.

## 3. The exact strict-witness search and its termination statement

For the supplied admitted \(N\) and positive rational \(\eta\), perform
the following finite work at stage \(k=1,2,\ldots\).

1. Construct the six rational polynomial approximations with
   \(\epsilon=2^{-k}\) exactly as in section 2.
2. Form the two independent-product determinant polynomials (2), then the
   scalar polynomial in (3), entirely by rational arithmetic.
3. Evaluate it at each rational mass
   \[
   -\frac1{2592}+\frac{2j}{2592\,2^k},
   \qquad j=0,1,\ldots,2^k.
   \]
4. Return the first mass for which the evaluated scalar plus the error
   (11) is strictly negative. The output includes the exact mass, \(N\),
   \(\eta\), both series orders, the beta interval, \(M\), all six raw
   enclosures, the two determinant enclosures, and the strict rational
   negativity margin. Otherwise proceed to the next stage.

**Soundness.** The recorded upper bound is an upper bound for the exact
expression in (3) at the exact coupling. Therefore every returned mass is
inside the admitted original cap, has \(\widehat\delta\ne0\), and obeys
the original strict physical residual bound. Its original mixing quotient
is finite, although no uniformly bounded mixing value is asserted.

**Completeness for strict witnesses.** If a real mass in the cap satisfies
(3), continuity gives a relative open interval on which that expression
is below one fixed negative number. This includes a one-sided interval
when the witness is an endpoint. The dyadic grids meet that interval for
all sufficiently large stages, and (11) tends to zero. At one such stage
the upper bound is negative and the search returns a mass. Conversely,
soundness proves that termination supplies a strict witness. Thus

\[
\boxed{
\text{this search terminates}
\quad\Longleftrightarrow\quad
\text{the supplied }(N,\eta)\text{ has an admissible strict witness}.
}
\tag{12}
\]

There is no unconditional termination assertion here. In particular,
equality at the target residual, a common zero, or the absence of any
negative value is never accepted by changing a strict inequality to a
nonstrict one. The preceding positive-margin algorithm `certify(N)` is
total; that theorem does not make this distinct existence search total.

For a returned negative margin one also obtains a certified interval of
successful masses. The original raw-amplitude mass degrees are at most
\(6N^4\), so their mass derivatives are bounded by \(6N^4M\) on
\(|m|\le1\). Direct differentiation of the two independent products gives

\[
|\partial_m P|,|\partial_m\widehat\delta|\le24N^4M^2,
\]

\[
\left|\partial_m\big(P^2-(\eta/N)^2\widehat\delta^{\,2}\big)\right|
\le96N^4M^4\big(1+(\eta/N)^2\big).
\tag{13}
\]

The interval centered at the returned rational mass with radius its
recorded positive negativity margin divided by
\(192N^4M^4(1+(\eta/N)^2)\), intersected with the original cap, therefore
still has at least half that strict margin. This is an independently
specified certificate radius after success, not a domain assumption used
to infer success.

## 4. Common zeros and the remaining original-family quantifier

The companion common-zero theorem proves that a numerator zero is an
admissible exact tuned mass precisely when the two original electric
responses do not both vanish there. At any determinant zero the original
mixing quotient has a genuine pole. A removable zero of the mass quotient
at such a point does not make the point admissible.

Nevertheless, if the mass quotient tends to zero along nearby regular
points, those points can satisfy (3) with finite, increasing mixing
quotients. The search retains them. It does not impose a uniform mixing
bound or discard a neighborhood because its central point is singular.
Whether such a family meets the further interacting-trajectory and source
requirements remains governed by the unchanged B08.4–B08.5 acceptances.

To complete B08.3 by this search, one must prove strict witnesses for every
sufficiently large admitted cutoff on some actual prescribed rational
precision sequence tending to zero, or prove admissible exact zeros.
For the original limiting requirement the equivalent existence statement
is: for every positive rational precision, all sufficiently large admitted
cutoffs have a regular mass with smaller scaled physical mass. These
quantifiers remain unproved. This is an existence equivalence; it alone
supplies neither a computable convergence modulus nor an effective
precision schedule. Any construction that needs effective selection must
justify the schedule or modulus it uses. Choosing \(\eta_N=1/N\) is one sufficient
stronger target; it is not equivalent to every allowed rate of vanishing.

The finite checks accompanying this note test its exact error arithmetic,
strict acceptance, independent products, pole and common-zero behavior,
and the rational coupling enclosure. Their polynomial fixtures are labeled
auxiliary. They do not evaluate the full \(N=36\) integral, construct an
actual tuned sequence, or establish a new score.
