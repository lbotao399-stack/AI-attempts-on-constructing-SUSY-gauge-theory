# Independent review: locality of the complete signed current inverse

**Date:** 29 November 2026, Asia/Shanghai. **Human owner:** Li Botao.
**Reviewer:** ChatGPT, GPT-6 Astra Pro, `/root/signed_conditioning`.
**Authors of the reviewed proof:** `/root` and `/root/relative_current`.
**Task:** cliff40-15; Issue 149; PR 166.

**Reviewed file:** [full_current_inverse_locality.md](../full_current_inverse_locality.md).
**Bytes:** 10,030. **SHA-256:**

```text
893050f3e8d8dfee0586992a704c6bd817d89fae1700a9e356868e69171d7599
```

**Verdict:** the stated full inverse locality theorem is proved on its
explicit finite domain. All original source factors and normalizations
are preserved. This review grants no score and proves no original
separated Ward quotient estimate.

The reviewer did not author the locality argument. The reviewer did
author its signed-coercivity companion, whose proof is separately
reviewed by `/root/relative_current`. That dependency and the reviewer
relationship are explicit; the checks below concern the new weighted
resolvent and complete-source argument.

## 1. Both nonnormal inverse-energy identities are correct

For the full invertible Wilson matrix, direct multiplication gives

\[
\begin{aligned}
D_W^{-1}\frac{D_W+D_W^\dagger}{2}D_W^{-\dagger}
&=\frac{D_W^{-\dagger}+D_W^{-1}}2,\\
D_W^{-\dagger}\frac{D_W+D_W^\dagger}{2}D_W^{-1}
&=\frac{D_W^{-\dagger}+D_W^{-1}}2.
\end{aligned}
\]

The first line bounds the squared norm of `D_W^{-dagger}h`; the
second bounds that of `D_W^{-1}h`. Since the original good event
has `Re D_W>uI/2`, both are bounded by

\[
\frac2u\operatorname{Re}(h^\dagger D_W^{-1}h).
\]

Their use together in the resolvent pairing therefore requires no
normality assumption. The right and left inverse rows are kept distinct.

## 2. The full scalar-weight perturbation and its energy estimate

The torus graph distance changes by at most one across every original
oriented hopping edge. It is a periodic scalar function, so its
multiplication preserves the antiperiodic spinor seam. Each of the
eight hopping terms has norm at most one, giving the exact bound

\[
8\bigl(\exp(u/512)-1\bigr)
\le16u/512=u/32.
\]

Here `0<u<=1` and the positive exponential series obeys
`exp(v)-1<=v/(1-v)<=2v` on `0<=v<=1/512`.
Multiplication by the original good-field inverse therefore has norm
at most `(2/u)(u/32)=1/16`. Factoring the perturbed matrix with the
inverse on the left gives the geometric-series norm `16/15`, with
the order used in equation (9) of the reviewed proof.

The second resolvent identity places `D_W^{-dagger}h` on the left
and the weighted inverse applied to `h` on the right. Using the
weaker factor two in place of `16/15`, its complete pairing is
bounded by

\[
\frac u{32}\cdot2\cdot\frac2u
\operatorname{Re}(h^\dagger D_W^{-1}h)
=\frac18\operatorname{Re}(h^\dagger D_W^{-1}h).
\]

This verifies equations (8)--(10), including the numerical constant.
The site scalar commutes with the full site-diagonal clover row, so
the same estimate applies with every original color-spinor row in
the actual current insertion. No clover leaf is changed.

## 3. Complete source-difference conditioning is eligible

The original coefficient-uniform event theorem applies to any complex
polynomial in the original link quaternions with single-link degree at
most 26. It is not restricted to positive polynomials, separable
endpoint coefficients, or coefficients bounded by a power of `N`.
The latter restriction occurs only in different inherited statements
that derive absolute finite-range errors from norm bounds.

The unweighted complete current is one such polynomial. The weighted
current minus that current is another: its exact endpoint coefficient
is

\[
\exp\!\left[
\frac{u}{512}
\bigl(\operatorname{dist}_N(x,y)-
      \operatorname{dist}_N(z,y)\bigr)\right]-1.
\]

It is fixed independently of the gauge fields. Its size does not
alter the degree. The full Pfaffian minor has degree at most 24 in
a link, and its two retained clover factors add at most two.
Taking the complete difference or summing all sites and spinors
only changes coefficients. Consequently the original degree-26
absolute-source probability estimate applies to that **whole
difference**, with no dimension or coefficient loss.

This also explains why it is necessary to condition the difference
itself. Separate absolute estimates for its two terms would not
retain the small good-field difference in equation (10). At source
zeros, including a total absolute source normalization equal to zero,
the unnormalized polynomial inequality remains valid; no singular
background inverse or division by that source is required.

## 4. Signed normalization and the two absorption steps

On the good event, the modulus of the original current pairing is
at most `32/u` times its real part. This follows from the two
different good-field bounds

\[
\|D_W^{-1}\|\le2/u,
\qquad
\operatorname{Re}D_W^{-1}\ge I/16.
\]

The absolute bad contribution of this complete source is therefore
at most

\[
\frac{32\eta_N}{u(1-\eta_N)}
\le\frac{32u}{649}\le\frac{32}{649}<\frac12
\]

times its real good contribution. The actual signed total has real
part at least half of the real good contribution. Division by the
same positive physical `Z_m` preserves this comparison. It is not a
comparison to a vacuum trace or an absolute normalized source.

For the complete difference source, its total absolute integral is
at most `1/(1-eta_N)` times its good absolute integral. Its good
absolute integral is bounded by one eighth of the unweighted good
energy from section 2. Combining with the preceding factor two gives

\[
\frac18\cdot\frac1{1-\eta_N}\cdot2
=\frac1{4(1-\eta_N)}\le\frac12.
\]

Thus equation (13) is valid as a relative estimate against the
Hermitian quadratic form of the actual full current kernel. Both
uses of the event theorem retain the full original source and its
physical normalization. They introduce neither an expectation of a
product in place of independent expectations nor a product in place
of the original complete source difference.

## 5. Full coercivity, inverse similarity, and the conclusion

The relative quadratic estimate implies that the conjugated complete
kernel's Hermitian part is at least half of the original Hermitian
part. The companion supplies the original quantitative coefficient

\[
\frac3{\exp(1)\pi\,2^{36}49^4\beta}.
\]

Hence the conjugated complete matrix has inverse norm at most
`exp(1) pi 2^37 49^4 beta/3`. This step uses its Hermitian-part
lower bound; it does not treat similarity as preserving singular
values.

The inverse of the conjugated matrix is exactly the conjugate of
the original whole inverse. At the fixed endpoint `y` the weight is
one. Reading the original `(x,y)` spinor block therefore gives

\[
\left\|
\left(
[\langle\chi(z)\chi(w)^T\rangle_m C]_{z,w}^{-1}
\right)_{x,y}
\right\|
\le
\frac{\exp(1)\pi\,2^{37}49^4\beta}{3}
\exp[-u\operatorname{dist}_N(x,y)/512].
\]

The substitutions `beta=4 log N` and `u=c_26/log N` yield exactly
the displayed `2^39` prefactor and length `512 log N/c_26` in the
reviewed theorem. Its explicit sufficient cutoff and signed mass
interval are inherited without enlargement. Since `c_26` is fixed
and positive, that length divided by `N` tends to zero.

The inverse is taken before any block is read, and every block keeps
all four spinors. The resulting estimate includes the diagonal
contact in the full kernel. It supplies no lower bound on the
separated current `c_2(N/3)` and no comparison of the complete ordered
Ward remainder with that current. Consequently it does not establish
nonvanishing of the original mixed determinant or a tuned Ward mass.
These scope statements in the reviewed proof are accurate.

## Verification scope

This is an independent analytic review of the entire 10,030-byte proof.
The source-difference eligibility, nonnormal identities, constants,
signed normalization and final inverse were checked above. No physical
gauge integral or finite-cutoff numerical experiment was substituted
for those arguments. No ledger or assessment file was changed.
