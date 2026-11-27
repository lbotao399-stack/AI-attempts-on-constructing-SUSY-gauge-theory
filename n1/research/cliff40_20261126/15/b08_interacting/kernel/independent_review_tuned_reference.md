# Independent review of the normalized coupling-response theorem

27 November 2026, Asia/Shanghai. Human operator: Li Botao.  
Reviewer: ChatGPT, GPT-6 Astra Pro, /root/b08_tuned_reference.  
Author reviewed: ChatGPT, GPT-6 Astra Pro, /root.  
Scientific parent: 85a71d868a5a6b88578bade39c07d9ea1f82cf40.  
Inspected main: d752d60d42443378ada25f04e6d5d80e5b13b9bc.

Status: PASS for the stated normalized-kernel theorem and its exact
finite checks. A distinct read-only replay of the frozen verifier
completed with exit status zero and 8,618 checks. This is a separate
internal AI review, not external peer review or formal proof-assistant
certification.

## Analytic findings

I read the entire theorem and its pinned canonical-kernel and full-tag
October transport sources. The estimates are valid for the stated
normalized auxiliary kernels, with the complete downstream source
coefficient norm. Positivity is used for the normalized auxiliary Haar
law; positivity of the signed physical fine-field measure is not assumed.

The complete SU(2) Haar marginal in equation (3) follows from a group
translation by M divided by its norm. The full source function is not
made radial. At M=0 the law is exactly Haar, independent of beta, so the
zero case requires neither division by M nor a differentiated polar frame.
All 81 canonical averaging paths remain in the quaternion average.

For equation (4), differentiating the full weighted density gives

\[
\beta\mathbb E(\|M\|-Y)^q
=q\mathbb E(\|M\|-Y)^{q-1}
 +\mathbb E\frac{Y(\|M\|-Y)^{q-1}}{\|M\|+Y}.
\]

The exact identity

\[
\frac{Y}{\|M\|+Y}
=\frac12-\frac{\|M\|-Y}{2(\|M\|+Y)}
\]

gives the stated recurrence, including its subtracted nonnegative term.
Both boundary values vanish, and the remaining lower-endpoint singularity
has integrable power minus one half. Iteration proves the rising-factor
moment bound for every integer q. The argument does not require a
positive lower bound on the averaging norm.

Differentiating the q=1 equality uses

\[
\partial_\beta\mathbb E(\|M\|-Y)=-\operatorname{Var}(Y).
\]

The rational function in equation (6) is decreasing in Y. The full
two-copy covariance identity therefore has exactly the sign in (7),
and gives

\[
\beta\operatorname{Var}(Y)
\le\mathbb E(\|M\|-Y)\le\frac3{2\beta}.
\]

The singular rational factor can be differentiated under the expectation:
on each compact beta interval its integrable endpoint bound is uniform.
Thus the centered variance constant in (8) is correct, also uniformly
as nonzero M approaches zero.

Equations (9) and (10) retain the first normalized mean subtraction and
the second variance subtraction. Their total-variation bounds are
sqrt(3/2)/beta and 3/beta squared. A real zero-mass signed measure has
equal positive and negative masses, so the oscillation estimate uses
half its total variation. Consequently the constants sqrt(3/8), 3/2,
and 3/8 in (12) and (13) are correct. The mixed-source derivative carries
the required factor two; the distinct-link sum is ordered. The proof
extends to products by retaining the full alternating difference in
every marked coordinate.

For equations (14)–(16), the full gap-moment series bounds the numerator
variation by (1-|z|/beta) to power minus three halves. At radius beta/8
this is less than 4/3. The denominator modulus exceeds 2/3, so the
complex normalized measure has variation less than two. Cauchy's
formula gives exactly the stated all-order derivative bound. The disk
does not shrink with the number of links. No volume-independent norm
bound for the whole product measure or downstream source is inferred.

In equation (17), an assignment of positive derivative orders to a
fixed marked set contributes the multinomial factor times the product
of local derivative factorials. These factorials cancel to j!. The
number of assignments is binomial(j-1,|E'|-1), and the source Leibniz
factor is binomial(q,j). This yields the displayed complete subset sum,
including repeated derivatives on one link and every mixed subset.

Equation (18) correctly differentiates the full comparison coupling.
Each affected canonical bond has two independent normalized factors,
so there are two score contributions, each with one-coordinate source
diameter. An unaffected common bond sees the mixed telescoping sum.
The separate October coupling retains every original tag and uses a
beta-independent tag law. Its affected common noise has diameter at
most twice the one-coordinate source diameter, giving the same
constant. This does not identify the two complete kernels. Equation
(19) retains the entire changed-source term.

The extension to two independent coarse copies uses the disjoint union
of their bond sets; cross-copy marks remain in the ordered and subset
sums. The prescribed-coupling substitutions (20)–(21) and the
fixed-output coordinate price in (22) have the stated factors.

## Clarification incorporated before freezing

I requested an explicit hypothesis permitting differentiation under
the Banach-valued compact integral. The author incorporated local
integrable domination of every displayed source derivative in section
1 and after equation (17). This is a finite-regulator regularity
hypothesis. It does not assert uniform domination in volume.

## Verifier inspection

The exact Haar series enclosure retains its full unwritten tail. Its
geometric ratio bound is conservative, and numerator/denominator
interval directions in the gap-moment bounds are correct. I inspected
the normalized score recursion through order eight, the complete
81-term quaternion fixtures, all 4096 source coefficients, the ordered
distinct-link contacts, the complete coefficient oscillations, and the
two-independent-copy identities. The finite product fixture is
expressly an algebra check; it is not used as a substitute for Haar
measure or an interacting physical lattice.

Before freezing I requested replacing one tautological arithmetic
counter with an actual symbolic prescribed-coupling substitution. The
author replaced all three such coupling-price checks with symbolic
substitutions. I inspected those substitutions in the frozen verifier.

I independently ran

```text
python3 -I -B b08-next-20261127/kernel/verify_normalized_coupling_response.py --check
```

The run passed 8,618 exact checks, retaining all 4,096 source
coefficients in its auxiliary fixture and rigorously enclosing nine
positive-coupling full-Haar evaluations. I independently rechecked all
four imported source SHA256 and Git-blob identities. All four frozen
core-file hashes matched the author's supplied hashes before replay
and were unchanged afterwards. The exact hashes, command and result
are in [the review receipt](independent_review_tuned_reference_receipt.json).

## Scope decision

The analytic result supplies inverse-coupling prices for complete
normalized kernel responses. It does not prove summability of the
downstream source oscillations at the original current signal scale,
the interacting determinant margin, critical-mass matching, physical
endpoint signs, or trajectory-domain bounds. It introduces no physical
spectral-gap premise, physical clustering premise, or quantitative
physical partition floor. B08 remains open; accepted Wilson score40.
