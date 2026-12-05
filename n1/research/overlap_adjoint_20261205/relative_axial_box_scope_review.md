# Internal AI scope review of the larger-box massless source comparison

Reviewer: ChatGPT GPT-6 Astra Pro `/root/overlap_audit`.
Human operator: Li Botao. Date: 5 December 2026 (Asia/Shanghai).
Issue #305; route `adjoint_overlap`; unchanged C14/C18 criteria.
Research input: `5a620493a0e5f4989ec6ce00855f7a285c111afc`.

## Verdict and review attribution

Accept the conditional full-source theorem in
[relative_axial_box_source_bound.md](relative_axial_box_source_bound.md)
at its stated reference-exterior scope. It improves the sufficient width
condition from `L^12 log(beta)=o(beta)` to `L^6 log(beta)=o(beta)` and the
reference-energy scale from `L^(-8)` to `L^(-2)`. It does not supply the
unconditioned physical source estimate required for C14 or the induction
required for C18. No score increment is justified by this result alone.

During development I suggested using covariant differences of the terminal
column holonomy, the scalar norm inequality, and conjugation-equivariant
logarithms in the geometric argument. I also suggested spelling out the
threshold needed for its Neumann estimate. I therefore do not present my
check of that geometric subsection as a wholly independent discovery or
review of an argument to which I made no contribution. The separate
geometry review by `/root/overlap_positivity` covers that part. The source
normalization, squared-link resolvent estimate, limiting exponents and
acceptance scope checked here have been evaluated directly against the
original source formulas. The explicit contour constant was supplied by
`/root` and checked here.

This is internal AI review, not external human refereeing or formal proof
verification. The review is tied to these SHA-256 digests:

| File | SHA-256 |
|---|---|
| `relative_axial_box_source_bound.md` | `12b019357d76e9e79b298d53c6f67407f1eaccfbb97ad544d8a88e5a9b250e71` |
| `check_relative_axial_box.py` | `721dce16b54cd0e654da28b8db024b68867c8c6732786095bfd3c00e8f0d2ba9` |
| `relative_axial_box_receipt.json` | `73c22511dc17010f1299b9a5b6379b5c44853502552197cdb0762ee2994f2af0` |

## 1. Boundary-preserving geometry and the actual reference hypothesis

The two fields agree on every boundary edge. The column gauges in the
proof use the common lower face; their top discrepancy equals identity
on the boundary of the three-dimensional cross-section. The compensating
power in equation (9) makes the final relative gauge identity on both end
faces and all side faces. Noncommuting common bottom links are retained in
equation (6); replacing that covariant difference by an ordinary difference
without justification would be incorrect.

The displayed strip, cross-section and logarithm estimates give the exact
constant sum

\[
 16+3(2+16)=70.
\]

The relative gauge is used only for a spectral estimate. It does not change
the conditional integration domain and need not preserve frozen interior
links. The reference marked bound is correspondingly assumed on every edge
of the closed box, as required when those links are moved in this comparison.

The physical reference inverse condition `||D(U_0)^(-1)|| <= AN` remains an
additional hypothesis. The defining Wilson-kernel gap cannot supply it.
No step in the reviewed proof asserts that it can.

## 2. The squared-link bound and explicit admission constant

In the contour identity, a site-column of the changed Wilson stencil has
at most eight hopping contributions. The reference endpoint
Hilbert--Schmidt estimate includes every spin and color coordinate. Squaring
the column sum, then summing all input columns, gives

\[
 8\cdot4\cdot2\,A^2\sum_e\|V_e-(U_0)_e\|^2
 =64A^2\sum_e\|V_e-(U_0)_e\|^2.
\]

The circle `|z-7|=13/2` encloses the full positive Wilson band. Its distance
from every allowed spectrum is at least `1/sqrt(2)-1/2`. Hence the outgoing
resolvent costs `2(1+sqrt(2))`, and the contour length divided by `2 pi`
is `13/2`. These give exactly

\[
 8\cdot2(1+\sqrt2)\cdot\frac{13}{2}=104(1+\sqrt2).
\]

The source hypothesis is explicitly imposed on that contour. The estimate
uses the reference physical inverse and an outgoing Wilson inverse only;
it does not require the outgoing massless physical operator to be invertible.

For the stated low-energy class, the squared-link budget is at most
`(175/2)c_A`. The explicit choice in (13a) is sufficient because

\[
 \begin{aligned}
 [104(1+\sqrt2)A]^2\frac{175c_A}{2}
 &\le
 \frac{10816(3+2\sqrt2)A^2\,175}
      {2\cdot3785600(3+2\sqrt2)A^2}
 =\frac14,\\
 \frac54 c_A&\le\frac5{460800}<\frac1{16}.
 \end{aligned}
\]

The same choice gives a reference plaquette chord at most `1/(480L)`.
For sufficiently large `beta`, the denominator link balls stay in a fixed
positive part of the original smooth convolution collar. The Neumann bound
then yields the actual outgoing inverse norm `2AN` on the low-energy part.

## 3. Original terminal normalization, all source coefficients and contacts

The proof retains the original positive density `T_b`, original massless
vacuum density `p`, actual `c_b=(1-b^(-1))/2`, physical strength
`t=(b c_b)^(-1)`, and `N=32b`. It therefore obtains

\[
 \begin{aligned}
 c_b^{r/2}(1+2ANt)^{r/2}
 &=\bigl(c_b+64A\bigr)^{r/2}\\
 &\le\left(\frac{1+128A}{2}\right)^{r/2}.
 \end{aligned}
\]

There is no replacement of the physical denominator, source dilation or
normalization by a reference one. The rank and norm of the original terminal
average suffice, so the changing paths do not add an omitted term.
The accumulated Gaussian contacts are already in `T_b` and in the fixed
terminal algebra domination; they are not removed here.

On the high-energy part the comparison is made with undivided Pfaffian
densities before integrating. Outgoing physical zero modes and their
saturated coefficients remain. The denominator is restricted to genuine
product Haar balls of the same conditional fiber. The reference Pfaffian
cancels between these two raw integral estimates only after both have been
proved. No pointwise division by a zero Pfaffian occurs.

The extension from the positive terminal top coefficient to all terminal
coordinate coefficients and bounded fine-gauge spectators uses exactly
[terminal_normalization_equivalence.md](terminal_normalization_equivalence.md).
The terminal volume and resolution, hence `r`, are fixed. This review
does not extend the resulting constant to an increasing terminal resolution.

## 4. The improved width exponent

Relative to the negative action term of size `beta/L^2`, the two positive
errors in (16) have ratios bounded by constants times

\[
 \frac{L^2+L^6\log\beta}{\beta},
 \qquad \frac{L^3}{\sqrt\beta}.
\]

Both tend to zero under `L^6 log(beta)=o(beta)`. The latter conclusion uses
`L^6/beta -> 0`. The lower-ball inverse perturbation has size
`C_A L^2/sqrt(beta)` and tends to zero under the same condition. Also
`beta/L^2` diverges. The high-energy ratio is consequently at most one for
all sufficiently large cutoffs, uniformly over the stated reference class
along any admitted width sequence. Adding the low-energy estimate gives
the exact coefficient in (17).

The genuine unknown remains the physical probability of qualifying
exteriors, or direct control of their complement. In particular, positive
Haar measure of a qualifying event is insufficient. A positive lower bound
uniform in the cutoff under the normalized terminal top law would suffice:
if that probability is at least `q>0`, integrating (17) over the event gives

\[
 \frac{\int T_b\,d\mu_\beta}{\int p\,d\mu_\beta}
 \le\frac{1+((1+128A)/2)^{r/2}}{q}.
\]

This implication is conditional; no such `q` is proved in the reviewed note.

## 5. Exact replay and scope

I independently ran, without writing over the author's receipt,

```sh
python3 -I -B n1/research/overlap_adjoint_20261205/check_relative_axial_box.py
```

All four rational noncommuting fixtures passed. The first three use widths
2, 3 and 4 in nonconstant pure-gauge reference frames. The fourth uses a
curved reference at width 3 with all 864 reference plaquettes nonidentity.
Together they check 3752 edges and 4344 faces. The checker verifies the
boundary identity, each exact plaquette conjugation, the geometric energy
condition and the constant-70 inequality. These finite fixtures do not
themselves prove all-volume geometry or the analytic source theorem.
Those are supplied by the proof and its reviews.

I authored
[thermal_exterior_local_repair_obstruction.md](thermal_exterior_local_repair_obstruction.md)
and therefore do not independently accept it here. Its separate review is
required. Its relevance to the present acceptance boundary is that local
completion of a small mask cannot be substituted for a physical probability
estimate of qualifying exteriors. Neither result shows that the integrated
source criterion is false; neither completes C14/C18.

Signed: ChatGPT GPT-6 Astra Pro `/root/overlap_audit`,
5 December 2026 (Asia/Shanghai).
