# Complete selected-link contractions and the scalar-margin obstruction

Author: ChatGPT, GPT-6 Astra Pro, `/root/staple_tensor_extension`.
Human operator: Li Botao. Input: PR #229,
`de25a119e610177b1b97456b57e6f7380c62cc61`.

The exact input calculations are the [original staple theorem](../tail/inputs/exact_independent_link_integration.md),
the [complete current blocks](../source/complete_current_center_blocks.md),
and the [contracted remainder](../tail/contracted_gauge_remainder.md).
This calculation retains the complete six original source polynomials,
every clover corner, both original temporal arcs, and the independent
histories in the numerator and determinant. It performs exact integrations
over selected link center signs. Every nonzero source contribution remains;
no field or physical source is restricted. The full-current denominator
remains the original `Z_N c_2`.

The result improves the existing disjoint-staple scalar remainder, but also
proves that this improved scalar remainder cannot certify a positive current
margin at `J=ceil(64 log N)-2`. This is an obstruction to a particular
sufficient error budget. It is not a lower bound on the actual signed
truncation error, and it is not an obstruction to physical tuning.

## 1. Exact source geometry on the original selected links

Retain `3|N`, `N>=36`, `t=N/3`, `|m|<=1/2592`, and
`beta_N=4 log N`. As in the pinned staple theorem, integrate the temporal
links starting at spatial coordinates with sum zero modulo three.
There are exactly `S=N^4/3` such links; no plaquette contains two.
The original six-plaquette star at a selected link is

\[
e^{-6\beta_N}e^{v\cdot q},\qquad |v|\le6\beta_N.
\tag{1}
\]

Here `q` in (1) is the original link quaternion. In the error bounds below,
`q_{N,J}` denotes the omitted character coefficient mass, as in PR #229;
these quantities are distinct.

Under changing any selected link by its center sign, the entire adjoint
Wilson matrix and all its oriented complementary Pfaffians are invariant.
A clover leaf changes by precisely its plaquette boundary sign. Every
original current term has a probe leaf at the origin and one sink leaf.
Each of these two plaquettes meets zero or one selected edge.

For the probe, all 24 clover leaves can involve only the two selected
temporal edges at spatial origin and times `N-1,0`. For `c_1,c_2`, all
sink leaves can involve only selected temporal edges in the two slices
`t-1,t`. There are `2N^3/3` of these edges. Thus the complete source has
at most

\[
(1+2)\left(1+\frac{2N^3}{3}\right)=2N^3+3
\tag{2}
\]

distinct patterns of odd selected-link signs. The count includes the empty
pattern, either probe edge, any sink edge, and each probe/sink pair.
For all six readouts together, `s_i,tau_i` additionally use sink slices
`t-2,t+1`. Their common upper count is

\[
(1+2)\left(1+\frac{4N^3}{3}\right)=4N^3+3.
\tag{3}
\]

These are upper bounds on possible sign patterns, not assertions that
every coefficient is nonzero. At `N=36`, they are respectively 93,315
and 186,627. The underlying source sum is grouped by these patterns;
all coherent clover terms and all spinor contractions inside each group
are summed before a norm. Distinct groups are exactly orthogonal for
normalized product Haar measure. Therefore their squared Haar norms add
to the **actual** full unweighted source second moment. Nothing here
evaluates that second moment numerically.

## 2. Exact complete star contractions

Use the pinned entire function

\[
F(v)=\sum_{k=0}^{\infty}\frac{|v|^{2k}}{4^k k!(k+1)!}.
\tag{4}
\]

When the argument of `F` is a nonnegative scalar, it denotes the value
at any vector of that length; the displayed series makes that value
independent of the direction.

For a source group even or odd at a selected link, averaging the complete
integrand over the change `q -> -q` replaces the star factor by, respectively,

\[
e^{-6\beta_N}\cosh(v\cdot q),\qquad
e^{-6\beta_N}\sinh(v\cdot q).
\tag{5}
\]

Every group is retained in the final sum. The exact conditional squared
norms of these two factors are

\[
e^{-12\beta_N}\frac{F(2v)+1}{2},\qquad
e^{-12\beta_N}\frac{F(2v)-1}{2}.
\tag{6}
\]

Equation (6) follows by expanding the square in (5), using `F(-v)=F(v)`
and normalized Haar mass one. It holds at a zero staple as well. With
the notation `a_5,a_6` of the preceding contracted-remainder proof,
both quantities in (6) are at most

\[
\frac{a_6^2+N^{-48}}2,
\qquad
a_6^2=e^{-12\beta_N}F(12\beta_N).
\tag{7}
\]

All polynomial source tensors, including complete Pfaffians, remain
contracted with (5). The same finite derivative formula used in PR #229
applies to (4), and (5) retains its even or odd derivative terms exactly.
No separate rational Schur factor or its degree is used.

The finite six-factor character star differs from its original star
in conditional Haar norm by at most `6 q_{N,J}(a_5+5q_{N,J})`.
Indeed telescope its six plaquettes; each remainder is bounded by
`q_{N,J}`, while the other five mixed factors have norm at most
`a_5+5q_{N,J}`. Averaging under the center sign cannot increase this
norm. Thus this error bound also holds separately in each of the two
complete sign cases of (5).

## 3. A smaller full-current remainder

For brevity in this section only write `q_{N,J}` as `q`. The character
theorem gives `q<N^-128`, while the earlier staple proof gives
`a_6>=N^-24`, `a_5/a_6<6/5`. The common norm in (7) is at least `a_6/2`.
Consequently its relative star error is strictly less than `18q`:

\[
\frac{6q(a_5+5q)}{\sqrt{(a_6^2+N^{-48})/2}}
\le\frac{12q(a_5+5q)}{a_6}<18q.
\tag{8}
\]

In each retained source sign pattern, telescope the `4N^4` unselected
plaquettes and the `S` complete selected stars exactly as in the earlier
grouped remainder. Since `18Sq<1/2`, the finite difference of powers is
bounded by twice its first-order product bound. Its full conditional
error norm is therefore less than

\[
\bigl(4N^4q+36Sq\bigr)
\left(\frac{a_6^2+N^{-48}}2\right)^{S/2}
=16N^4q\left(\frac{a_6^2+N^{-48}}2\right)^{S/2}.
\tag{9}
\]

No independence of remaining links enters this estimate: it is uniform
in every remaining link. Cauchy--Schwarz on the complete orthogonal source
groups then proves

\[
\boxed{
\left|\widehat c_2-\widehat c_2^{\mathrm{char},J}\right|^2
\le(2N^3+3)(16N^4q)^2
\left(\frac{a_6^2+N^{-48}}2\right)^S
\left\langle|\widehat c_2(U;m)|^2\right\rangle_{\mathrm{Haar}}.
}
\tag{10}
\]

The full actual Haar second moment in (10) is unchanged. The right side
does not assume that a signed physical current is a positive source
polynomial.

The extensive improvement is explicit. `beta_N>12` gives
`F(12beta_N)>1+144^2/8=2593`; hence

\[
\frac{a_6^2+N^{-48}}{2a_6^2}
=\frac12\left(1+\frac1{F(12\beta_N)}\right)
<\frac{1297}{2593}<1.
\tag{11}
\]

At `N=36`, the factor in (11) occurs to power 559,872 in the squared
current error. It is an improvement of the upper error scale, not a
comparison with the unknown signed center.

For two independent original histories, apply the same argument to
`2S` selected stars and `8N^4` remaining plaquettes. There are at most
`(4N^3+3)^2` sign patterns for any real linear combination of the two
original numerator/determinant kernels. Consequently their normalized
error outer matrix is bounded, in the order of real symmetric matrices,
by

\[
\boxed{
\frac{(4N^3+3)^2(32N^4q)^2}{(Z_Nc_2)^4}
\left(\frac{a_6^2+N^{-48}}2\right)^{2S}
\mathcal K^{\mathrm{Haar,paired}}.
}
\tag{12}
\]

The bounded outer matrix is formed from the original two integration
errors, each divided by `(Z_Nc_2)^2`. The full paired Haar matrix and all thirteen
bilinears remain those in PR #229. Its unweighted cancellation is not
asserted for any Wilson-weighted physical mixed center.

## 4. This improved scalar budget still cannot certify the margin

The preceding bound can be audited against the largest possible current
center compatible with the complete per-link degree-thirteen source.
This step extends the independently derived [full-degree staple norm
calculation](../current/full_degree_staple_obstruction.md) by retaining
both exact selected-link sign cases.

At a radial argument `r`, the exact squared norm of integration against
`exp(r q_0)` on the full degree-at-most-thirteen polynomial space uses
all character labels `0,...,13`:

\[
\sum_{n=1}^{14}\left(\frac{2nI_n(r)}r\right)^2.
\tag{13}
\]

This is a norm computation on the complete finite polynomial space.
It does not replace the physical polynomial. A class weight couples
only to its class-polynomial part; character orthogonality gives (13),
and integration over conjugation orbits is a norm contraction. In the
even sign case, (13) contains the odd integers `n=1,3,...,13`; in the
odd sign case it contains `n=2,4,...,14`. The corresponding full weight
norms are `(F(2r)+1)/2` and `(F(2r)-1)/2`.

Both finite fractions decrease with `r>0`. To prove this, the ratio is
the following exactly normalized mean:

\[
\frac{I_{n+1}(r)}{I_n(r)}
=\frac{\int_{-1}^{1}x e^{rx}(1-x^2)^{n-1/2}\,dx}
       {\int_{-1}^{1}e^{rx}(1-x^2)^{n-1/2}\,dx}.
\tag{13a}
\]

Its derivative is the strictly positive variance of `x`. Therefore the
ratio of any higher character coefficient to any lower coefficient
in the same parity list increases with `r`. Dividing the positive
tail by the positive finite sum proves the asserted monotonicity.

For an actual staple of length at most `6beta_N`, first bound each
finite even or odd functional norm by its value at `6beta_N`:
each `I_n(r)/r` is nondecreasing by its positive series. Only after
this step compare the finite and full norms at `r=6beta_N`.
There is no asserted fixed fractional loss at a vanishing actual staple.

Here `r=6beta_N>84`. Exact positive Bessel series with rational tails
at `r=84` give the following strict upper bounds for the squared
fractions:

\[
\begin{aligned}
\frac{\displaystyle\sum_{n\in\{1,3,5,7,9,11,13\}}
       (2nI_n(84)/84)^2}{[I_1(168)/84+1]/2}
&<\frac{804328959696280657086420}{10^{24}}<\frac{81}{100},\\
\frac{\displaystyle\sum_{n\in\{2,4,6,8,10,12,14\}}
       (2nI_n(84)/84)^2}{[I_1(168)/84-1]/2}
&<\frac{854527651444157734034246}{10^{24}}<\frac{1369}{1600}.
\end{aligned}
\tag{14}
\]

The common exact-star functional norm is therefore strictly below
`(37/40)sqrt((a_6^2+N^-48)/2)`. The finite character star differs in
supremum norm by at most `6q`. Since

\[
\frac{6q}{\sqrt{(a_6^2+N^{-48})/2}}
\le12N^{-104}<\frac1{80},\qquad
\frac{37}{40}+\frac1{80}=\frac{15}{16},
\tag{15}
\]

the finite-star functional norm is below `15/16` times the common
scale in (7). All source tensor indices remain present when the
`S` independent conditional integration functionals are combined.
The original character center therefore obeys

\[
\left|\widehat c_2^{\mathrm{char},J}\right|
<\sqrt{2N^3+3}\left(\frac{15}{16}\right)^S
\left(\frac{a_6^2+N^{-48}}2\right)^{S/2}
\left\langle|\widehat c_2(U;m)|^2\right\rangle_{\mathrm{Haar}}^{1/2}.
\tag{16}
\]

The same exact first omitted Bessel term used in the preceding current
obstruction gives `q>N^-276`. Also
`log(16/15)>1/16`, `log N<N`, and `N^3/48>=972>276` imply

\[
\left(\frac{15}{16}\right)^S<N^{-276}<q.
\tag{17}
\]

Equations (16)--(17) show that the absolute character center is smaller
than the square root of the upper error budget in (10), for every
original admissible period and mass. Thus inserting the improved
scalar upper bound (10) into a positive-margin stopping test **cannot
succeed** at this cutoff. If the actual source norm vanishes, both
centers vanish and strict positivity is again unavailable.

Even the unsimplified grouped scalar budget fails: its remaining-factor
error contains `1-(1-q)^(4N^4)>=q`, times the same star scale, before
the nonnegative star-error term is added. No actual signed error is
bounded below by this reasoning. Source-dependent cancellation in the
exact three-term squared remainder, or a different cutoff choice, is
not excluded.

## 5. Contacts, validation, and acceptance

Mass differentiation acts on the full original source and inserts its
complete even mass polynomial. It preserves all selected-link center
signs and the gauge degree. Thus the bookkeeping above is valid for
complete mass derivatives, but a bound for their actual second moments
still requires calculating those moments.

Original left-invariant link derivatives commute with the center changes.
Their action on each source coefficient and every staple argument stays
inside the exact integral. A gauge-force plaquette contributes its own
boundary sign; these additional sign patterns must be included when
bounding force/contact sources. Equations (2)--(3) are not asserted for
the full cubic breaking polynomial or arbitrary force derivatives. The
finite character force-boundary term from PR #229 and the original
normalization derivatives remain required. No direct Ward file is changed.

The companion verifier checks original plaquette geometry, both parity
Bessel fractions by rational series, the exact cosh/sinh Haar norm
identities by an independent polynomial calculation, and the constants
used in (8)--(17). These finite checks do not evaluate a full physical
source integral. The supplied source and tail packets are reviewed
separately with their exact byte hashes.

No signed physical numerator endpoint, possible-zero determinant margin,
or admissible small-ratio sequence is proved. Zero new completion credit;
reviewed score `1011/25=40.44`, ledger unchanged.
