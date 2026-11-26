# Complete higher-fermion contraction in the flat linearized step

24 November 2026, Pacific date. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, coordinating agent.
Issue 72; canonical input a573a6a4aab8412655530317e6e4fae2dac7e617.
Independent AI review is required.

This note bounds every retained fermion degree at least four at once.
It concerns the derivative of the complete output with respect to its
incoming interaction, at the full flat Gaussian reference. Every lower
degree is also kept in the exact output and must be handled by its actual
coefficient tests. No part of the physical action is omitted.

The extension to the interacting curved gauge integral requires its
complete background-support map. It is not implied by the present
flat statement.

## 1. The actual reference and the norm

Use the complete grouped Gaussian with starting depth \(b=3^j\) and
grouping \(L=3^k\). Its full inverse and mean are the matrices in
[grouped_covariance_and_original_sources.md](sources/grouped_covariance_and_original_sources.md).
The conditional covariance includes the charge inverse and obeys
\[
\|\mathcal R_{b,L}\|\le327L.
\tag{1}
\]
The complete spinor block of the fine-to-coarse mean, at every fine
offset in the coarse cell and coarse displacement \(n\), obeys
\[
\|\mathcal M_{b,L}(r,n)\|
\le2^{23}L^{-3/2}e^{-\sigma|n|_1}.
\tag{2}
\]
The source's \(\sigma=(2^{21}\pi^2)^{-1}\) is fixed independently of
\(b,L\) and volume. Flat holonomies and all winding paths are retained.

Use a complete canonical coefficient norm with the same fermion radius
\(h\) on input and output, where
\[
h\ge1+2\sqrt{327L}.
\tag{3}
\]
An input coefficient has a declared finite connected fine-site support
containing all its fermion positions. The rooted norm sums its absolute
coefficient times \(h\) to the full fermion degree and the support
weight \(e^{a|Y|}\), over every support containing a fixed fine root,
then takes the supremum of that root.
The output uses coarse-site supports and the same exponent.
At this flat step the coefficient may contain fixed transported
spinor/color contractions; its gauge coefficient is frozen.

Choose \(0<a\le\sigma/4\), and use the exact lattice sums \(S_0,S_1\)
already defined in the curved-reference proof. Define the explicit
constant
\[
C_{\rm row}(a)
=12\cdot2^{23}e^{4a}
 [S_1(e^{-\sigma/2})+5S_0(e^{-\sigma/2})].
\tag{4}
\]
The complete mean's row coefficient sum, and its corresponding sum
weighted by the number of possible roots on an attached coarse
coordinate path, are both bounded by
\[
\alpha=C_{\rm row}(a)L^{-3/2}.
\tag{5}
\]
For (5), assign the mean coefficient in (2) its complete coordinate
path from the input cell to the retained endpoint. Its length is
\(|n|_1\). The number of vertices and allowable root translates is
at most \(|n|_1+1\). The conservative constants in (4) also cover
endpoint conventions. The factor twelve bounds every complete
spinor-color scalar row by its block norm. The remaining exponential
sum follows directly from (2).

## 2. All degrees of one complete Gaussian moment

For an input monomial of degree \(p\), choose any \(r\) of its rows
to remain in the conditional mean. All other \(p-r\) rows are
contracted by the complete covariance. The Pfaffian Gram bound gives
at most \((327L)^{(p-r)/2}\) for this entire contraction.
It already sums all its Wick pairings. If \(p-r\) is odd the term
vanishes, but keeping its positive majorant only enlarges the bound.

Put \(\beta=\sqrt{327L}/h\), so \(\beta<1/2\) by (3).
After the input factor \(h^p\) is removed, the degree-\(r\) output
norm is at most
\[
\binom pr\alpha^r\beta^{p-r}.
\tag{6}
\]
There is no extra pairing factorial. All retained degrees from zero
through \(p\) remain in the exact conditional polynomial.

For the complete set of retained degrees \(r\ge4\), use the elementary
integer inequality
\[
\binom pr\le\binom p4\binom{p-4}{r-4},\qquad 4\le r\le p.
\]
It follows because the ratio of the right-hand side to the left-hand
side is \(\binom r4\ge1\). Summing every \(r\) therefore gives
\[
\sum_{r=4}^p\binom pr\alpha^r\beta^{p-r}
\le\alpha^4\binom p4(\alpha+\beta)^{p-4}.
\tag{7}
\]
This includes input interactions of every higher fermion degree;
no upper degree independent of volume has been imposed.

## 3. The full rooted sum

Compress the original connected fine support to its coarse cells
and join every retained leg by its declared mean path. This union
is connected. Its weight is at most the product of the incoming
weight and all attached path weights.

A specified output root lies either in the compressed incoming
support or in at least one attached path. The first choice costs
at most \(L^4\) incoming roots, the actual number of fine offsets.
For a chosen attached leg and fixed relative mean path, each of its
vertices supplies at most one translate that contains the output
root. The corresponding path sum is already included in (4).
Its fine endpoint is a valid incoming root, again with \(L^4\)
possible offsets. There are at most \(p\) such legs. Thus the
rooted cost is bounded by \((p+1)L^4\), with (5) on each retained
leg. No additional fine-volume factor enters.

If \(\alpha\le1/16\), then \(\alpha+\beta<9/16\). Summing the exact
positive generating series bounds every input degree uniformly:
\[
\begin{split}
\sum_{p=4}^{\infty}(p+1)\binom p4q^{p-4}
&=5\sum_{n=0}^{\infty}\binom{n+5}{5}q^n\\
&=\frac5{(1-q)^6},\qquad 0\le q<1.
\end{split}
\tag{8}
\]
The first equality uses
\((n+5)\binom{n+4}{4}=5\binom{n+5}{5}\).
With \(q=9/16\),
\[
5\left(\frac{16}{7}\right)^6<1024,
\qquad
83886080<120472576.
\tag{9}
\]

For a general complete incoming coefficient family, absolute summation
and (6)--(9) consequently give
\[
\boxed{\quad
\|\hbox{all retained degrees at least four in }
                 \langle V\rangle_{\rm full\ Gaussian}\|_{\rm root}
\le1024\,C_{\rm row}(a)^4L^{-2}\|V\|_{\rm root}.
\quad}
\tag{10}
\]
The same calculation bounds the indicated part of the full logarithmic
output derivative at interaction zero, because
\[
\left.\partial_t\log
       \langle e^{tV}\rangle_{\rm full\ Gaussian}\right|_{t=0}
 =\langle V\rangle_{\rm full\ Gaussian}.
\tag{11}
\]
Its complete scalar, quadratic and other lower coefficients are still
given by this identity. The separately proved quartic-to-mass response
is one of them. Equation (10) supplies no bound that deletes that mass
response.

One fixed grouping gives contraction by at most one half if
\[
L\ge3^{64},\qquad
L^3\ge256C_{\rm row}(a)^2,\qquad
L^2\ge2048C_{\rm row}(a)^4.
\tag{12}
\]
Choose a preliminary \(a\) independently of \(L\), or use its value
\(\sigma/4\) as an upper bound in (4), before choosing the power of
three \(L\). Intersecting the final exponent with the smaller
curved-history exponent cannot increase (4). There is no circular
choice of the grouping factor.

## 4. Physical boundary of this estimate

The original sources are kept in the exact grouped Gaussian identity,
including its full quadratic contact and the translation of the entire
interaction. Equations (6)--(12) estimate the source-free coefficient
of the interaction derivative. They are not a claim about the whole
physically normalized source hierarchy.

The proved curved-history mean is small at each admitted history.
Turning (10) into a complete curved interacting estimate additionally
requires the corresponding coarse rooted norm for every background
support generated by the covariant inverse, normalized gauge
integration and stationary substitution. A pointwise bound alone
does not establish that sum. The nonlinear logarithmic remainder
also needs its actual analytic map estimate and next-input budget.

The scalar contribution with its factor \(g^{-2}\), all sixty-eight
extracted coefficients, rough histories, and complex-mass dependence
must be carried with that same step. No C15 completion is inferred
from the flat linear contraction (10).
