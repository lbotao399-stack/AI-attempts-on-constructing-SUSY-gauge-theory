# Original-current margin, complete Haar moments and contracted gauge error

**Input:** PR #229, `de25a119e610177b1b97456b57e6f7380c62cc61`.
**Route:** original Wilson–Majorana, Issue 149, B08.3.
**Reviewed input:** `1011/25 = 40.44`. **New completion credit claimed:** zero.

This packet proves that the inherited scalar current stopping test cannot
succeed at its logarithmic character cutoff, even when supplied the actual
complete Haar second moment. It then retains the volume suppression in a
contracted gauge remainder and gives exact original-source contractions for
the current norm and the signed remainder. No positive physical current
margin, numerator endpoints, determinant exclusion or tuned sequence is
obtained. The direct Ward lane, existing packets, ledger and rubric are
unchanged.

The physical parameters throughout are

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad |m|\le1/2592,
\quad\beta_N=4\log N.
\]

Every original clover leaf, spinor readout, Pfaffian polynomial, mass and
gauge contact, cubic insertion and normalization contact remains. The
original two thermal arcs and antiperiodic seam are unchanged. Numerator
and determinant products retain two independent full histories.

## 1. The old current stopping test fails for every original mass

The complete current polynomial and its finite character center are the
original `hat c_2(U,m)` and `hat c_2^{char,J}`. The omitted positive
one-plaquette coefficient mass is `q_{N,J}`, as in PR #229. At
`J=ceil(64 log N)-2`, the exact disjoint temporal staple batch gives

\[
\frac{|\widehat c_2^{\mathrm{char},J}|}
{\sqrt{\langle|\widehat c_2(U,m)|^2\rangle_{\mathrm{Haar}}}}
<16^{-N^4/3}<N^{-276}<q_{N,J}
\le1-(1-q_{N,J})^{6N^4}.
\]

The Haar second moment here is the actual complete source moment, not
an absolute coefficient budget. It is nonzero by the inherited strict
physical current lower bound. Thus the proposed old lower margin is
strictly negative at every mass in the stated window. This is an
obstruction to the error certificate, not to physical mass tuning.

The exact integration functional on the complete degree-thirteen link
polynomial gives the stronger bound

\[
\frac{|\widehat c_2^{\mathrm{char},J}|}
{\sqrt{\langle|\widehat c_2(U,m)|^2\rangle_{\mathrm{Haar}}}}
<\left(\frac{15}{16}\right)^{N^4/3}
\left[e^{-12\beta_N}\frac{2I_1(12\beta_N)}{12\beta_N}\right]^{N^4/6}.
\]

It uses every coefficient of the original polynomial. The key finite
calculation has the exact rational enclosure

\[
\frac{829428305570219195560332}{10^{24}}
<\frac{\sum_{n=1}^{14}(2nI_n(84)/84)^2}{I_1(168)/84}
<\frac{829428305570219195560333}{10^{24}}<\frac{121}{144}.
\]

The ratio decreases with its positive radial argument, because the
derivative of a consecutive Bessel quotient is a strictly positive
variance. Since `6 beta_N>84`, this proves the displayed current bound
at every original period. The grouped scalar error budget below is at
least `q_{N,J}` times its last factor, while
`(15/16)^(N^4/3)<N^-276<q_{N,J}`. Therefore that budget also fails for
**every original mass and period**, removing the earlier
`beta_N>=1024` restriction. This compares the center with an upper
error budget; it does not lower-bound the actual signed error.

[Exact complete functional norm and all-period proof](current/full_degree_staple_obstruction.md).

[Complete all-period calculation](current/old_current_margin_obstruction.md).

## 2. Contracted gauge remainder on the actual trajectory

For this paragraph use the bound already defined in the tail proof,

\[
a_k=\left[e^{-2k\beta_N}\frac{2I_1(2k\beta_N)}{2k\beta_N}\right]^{1/2}.
\]

The normalized Haar norm is taken over every original gauge link;
`w` is the original Wilson gauge weight and `w_J` its finite character
product. The exact batch contains `N^4/3` temporal links with no two in
one plaquette. Combining all six incident factors before bounding gives

\[
\begin{aligned}
\|w-w_J\|_2\le{}&[1-(1-q_{N,J})^{4N^4}]a_6^{N^4/3}\\
&+(1-q_{N,J})^{4N^4}
\left[(a_6+6q_{N,J}(a_5+5q_{N,J}))^{N^4/3}-a_6^{N^4/3}\right].
\end{aligned}
\]

This bound is less than `N^{-123}` times the corresponding displayed
upper bound for `||w_J||_2`. The latter is an upper scale; it is not a
lower estimate for the actual norm or the current center.

At the same cutoff, the original minimum one-plaquette weight is
`N^{-8}`. Consequently the finite character kernels are pointwise
positive and

\[
|w-w_J|<12N^{-116}w,
\]

\[
|w(U_1)w(U_2)-w_J(U_1)w_J(U_2)|
<24N^{-116}w(U_1)w(U_2).
\]

These inequalities control the gauge weight. Signed complete Pfaffian
and source coefficients still prevent a relative signed-current estimate
without an additional contraction.

The exact source-weighted squared remainder keeps all three terms
`w^2-2ww_J+w_J^2`. Every selected link is integrated with the complete
entire Haar moment tensor, including zero staples and singular retained
Pfaffian charts. The corresponding two-history Gram computation has
39 unpaired or 63 paired single-history weighted bilinear families before
reuse. These are family counts, not computational speedups. The weighted
off-diagonal entry must be calculated; the unweighted cancellation cannot
be imported into it.

A compatible six-staple local method check gives the first nonzero
coefficient `9/400` in its squared Haar remainder. It uses an original
star geometry, but it does not evaluate the complete physical source or
the physical mass condition.

[Full bounds, tensors, contacts and finite calculation](tail/contracted_gauge_remainder.md).

## 3. The actual complete source second moment

Group the existing original current terms by their probe plaquette and
sink plaquette. There are `24` probe leaves and `9N^3` geometric sink
plaquettes. Four coherent corner amplitudes belong to each spatial sink
plaquette, and two to each temporal sink plaquette. The complete
Pfaffian and signed spinor readout stay inside each group.

Different geometric pairs have distinct link-center signs. The original
probe and sink supports are disjoint, so exact full Haar integration
gives

\[
\left\langle\widehat c_2(U,m)^2\right\rangle_{\mathrm{Haar}}
=\sum_{p,r}\left\langle
\big(\widehat c_2^{p,r}(U,m)\big)^2
\right\rangle_{\mathrm{Haar}}.
\]

Here `p,r` identify those original geometric probe and sink plaquettes;
the superscript denotes the entire coherent group. All signed corner
cross terms remain inside its square. The exact number of groups is
`216N^3`; the surviving ordered original leaf-pair terms number

\[
24[3N^3\,4^2+6N^3\,2^2]=1728N^3.
\]

At `N=36` these are respectively `10077696` and `80621568`, compared
with `722204136308736` ungrouped leaf-pair terms. They are not counts of
Pfaffian monomials or all tensor operations, and they are not numerical
values of the Haar moment.

The same exact full center-sign sums match the finite character current
center and its error to these complete source groups. Their squared
gauge errors are signed correlations of `w-w_J` with its center-transformed
copy. The full/full term uses local plaquette couplings zero or
`2 beta_N`; the exact disjoint staple integration applies to it. All
mixed finite/full contractions and force-induced boundary changes are
retained. No physical current sign follows from the diagonal norms.

[Original geometry, all bilinears and signed matching contractions](source/complete_current_center_blocks.md).

## 4. Complete selected-link signs give a smaller error budget

All original current terms occupy at most `2N^3+3` sign patterns on
the selected temporal links. Every coherent group is retained. Exact
integration under each link center change gives the even and odd star
factors `exp(-6 beta_N) cosh(v dot q)` and
`exp(-6 beta_N) sinh(v dot q)`. Their squared Haar norms are exactly
`exp(-12 beta_N)(F(2v)+1)/2` and
`exp(-12 beta_N)(F(2v)-1)/2`.

Using `a_6` from Section 2, the complete original current obeys

\[
\left|\widehat c_2-\widehat c_2^{\mathrm{char},J}\right|^2
\le(2N^3+3)(16N^4q_{N,J})^2
\left(\frac{a_6^2+N^{-48}}2\right)^{N^4/3}
\left\langle|\widehat c_2(U,m)|^2\right\rangle_{\mathrm{Haar}}.
\]

Its squared star scale improves by the extensive factor
`(1297/2593)^(N^4/3)`. Both independent histories give a corresponding
bound for the complete paired error Gram at its original denominator
`(Z_N c_2)^4`. Separate exact even and odd Bessel functional norms
prove that this particular improved scalar budget also cannot certify
a positive current margin at the inherited cutoff, at any original
period or mass. The remaining signed source-dependent contraction is
not bounded below by this obstruction.

[Complete selected-link contractions, constants and scope](staple/complete_selected_link_contractions.md).

## 5. Review, verification and acceptance scope

The three recovered unpublished components retain their original
attribution. New calculations are by `/root/current_margin_audit` and
`/root/staple_tensor_extension`; integration is by `/root`. Distinct
current analytic reviews and the independent scope decision by
`/root/signed_acceptance` are recorded under `reviews/` and `acceptance/`.
Incomplete historical draft review artifacts are not used as evidence.
These are internal AI reviews, not external human refereeing or formal
verification.

Five primary programs contain **19 exact scientific groups** and **2
input-provenance groups**, within 21 declared groups. Two further
packet-provenance checks bind the original source and review bytes.
The complete-period geometry checks include `N=36` and `N=39`. Bessel
enclosures use rational series and certified remainders; an independent
recurrence implementation checks their full, even and odd endpoints.
Reviewer calculations and repeated replays add no primary groups.
The uniform conclusions depend on the displayed analytic proofs.

The read-only packet gate verifies all frozen input and review hashes,
then executes the primary checks with

```sh
python3 -I -B n1/research/cliff40_20261126/15/b08_bv_current_margin_20261129/verify_packet.py --replay
```

Both hatted physical readouts retain their original normalization
`(Z_N c_2)^2`. The missing acceptance evidence is still an actual
same-mass determinant exclusion together with an admissible family
satisfying

\[
\boxed{
\widehat\delta_N(m_N)\ne0,
\qquad N\left|\frac{P_N(m_N)}{\widehat\delta_N(m_N)}\right|
\longrightarrow0,
\qquad\beta_N=4\log N,
\qquad |m_N|\le1/2592.}
\]

No such family is established. A fixed-coupling signed numerator bracket
with determinant exclusion on its possible-zero set remains sufficient;
no uniqueness, simple-root or stronger condition is added. The reviewed
score remains **40.44**, and **40.45 is not established**.
