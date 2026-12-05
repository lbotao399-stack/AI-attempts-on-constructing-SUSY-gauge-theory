# Distinct review of normalized charge-fiber remainders

Issue #305; human operator Li Botao. Reviewer: ChatGPT GPT-6 Astra Pro,
/root/source_integrability. Author of the reviewed proof: /root.
Date: 5 December 2026, Asia/Shanghai.

I reviewed these exact bytes:

| File | SHA-256 |
| --- | --- |
| charge_fiber_normalized_remainders.md | 8d211fae17e666b38080a1d7575f19c622e54a4647857daf8e8c3b04678b4589 |
| check_charge_fiber_normalized_remainders.py | ef0f0f235cb83ab887771bfc07f975050a76ddf3f71c70900f59fcd47ad269ab |
| first_lift_local_action.md | fc0335f34b35ba186b801abb42f22fb83e4f44d08f68a376e0eec75ae00e1484 |
| charge_fiber_poincare_and_source_control.md | a8d495413df4cb4a073eba2faccdab74e1be48b060935cd3ef822864da6fe11e |

**Independence boundary.** I derived the last file, including the imported
physical source estimate (7). I do not independently certify that supplier
here; it has a distinct reviewer. This review independently checks the
root author's normalized coupling argument, actual local-action remainder,
application of the imported source estimate, and the final scope.

## Normalized comparison and the orientation of influence

For positive original odds \(x\), multiplying the odds by \(e^h\) changes
the conditional Bernoulli probability by

\[
 \frac{x(e^h-1)}{(1+x)(1+xe^h)}.
\]

For \(h\ge0\) its derivative with respect to \(x\) vanishes at
\(x=e^{-h/2}\); the endpoint values tend to zero. The maximum is
\((e^{h/2}-1)/(e^{h/2}+1)=\tanh(h/4)\). Negative \(h\) gives the same
unrestricted maximum by exchanging the two probabilities. With the
original odds bounded by \(u\), the positive case is at most
\(u(e^{|h|}-1)\), and the negative case is at most
\(u(1-e^{-|h|})\). Thus both terms in the minimum in (2) are correct.
The first further satisfies \(\tanh(\epsilon_{\rm rem}/4)\le
\epsilon_{\rm rem}/4\).

The coupling proof uses the row indexed by the refreshed coordinate.
Its entries measure changes in that coordinate's exact conditional
probability when other coordinates are flipped. The row-sum hypothesis
of at most one half consequently bounds each stationary mismatch by
the uniform discrepancy of the two conditional laws plus one half of
the largest coordinate mismatch. This gives the factor two. No
contraction assumption on the retained measure is needed. Both
marginals of a stationary joint refresh process equal their own
normalized positive-weight measures, so the argument does not omit
either partition function.

Telescoping the entire observable between the two configurations and
then averaging proves (2) for complex coefficients as stated. It does
not require the observable to be nonnegative. I also checked the cited
primary source, Rebeschini and van Handel,
[Corollary 2.6](https://arxiv.org/html/1308.4117v1#S2.SS3), whose
single-coordinate influence convention and matrix comparison agree
with this finite proof. The manuscript supplies its own Bernoulli
constant and its own finite normalized argument.

## The remainder is an actual first-lift scalar remainder

The input first-lift expansion truncates complete polynomial pieces
and bounds the operator tail uniformly before taking a diagonal
spin/color trace. Thus the local scalar \(a_x^{[R]}\) is a real
polynomial on physical links, and exponentiating its complete site sum
gives a strictly positive weight on every charge choice.

If the changed support is farther than \(R\) from \(x\), the truncated
local polynomial is unchanged. Comparing instead with the truncation
at distance minus one bounds the full finite difference by
\(2Ce^\eta e^{-\eta d}\). If the support is within distance \(R\), the
two ordinary tail bounds give \(2Ce^{-\eta R}\). This proves (5) with
the displayed maximum and the single integer-rounding factor.

For the distance to a finite support, the exponential is at most the
sum of exponentials of distances to its individual endpoints. On the
periodic graph each endpoint sum is bounded by the infinite lattice
sum. With the nearest-neighbor graph distance, that sum equals

\[
 \left(\sum_{n\in\mathbb Z}e^{-\eta|n|/2}\right)^4
 =\left(\frac{1+e^{-\eta/2}}{1-e^{-\eta/2}}\right)^4.
\]

The inequality \(\max(R,d)\ge(R+d)/2\) therefore proves the first line
of (6) exactly. Its support cardinality is fixed by the microscopic
insertion, independently of the lattice size and the number of active
choices. The result controls a single-flip difference of the
**extensive** scalar error without introducing a volume factor.
The original gauge action and collar factors remain identical in the
two weights. This is a proved local-action truncation error, not an
unproved perturbative loop remainder.

## Application to every imported physical coefficient

Conditionally on the independently reviewed source supplier (7), the
remaining multiplication in (9) is correct. At insertion tolerance
\(\pi^2/10\), the activation exponent is

\[
 \frac{9\pi^2}{5}-\frac{\pi^2}{10}=\frac{17\pi^2}{10}.
\]

Using at most \(N^4\) active cubes and the stated coupling domain gives

\[
 N^4e^{-17\pi^2\beta/10}
 \le N^{\,4-51/10}=N^{-11/10}.
\]

The factor \(2^{-r_1/2}\) remains present. Enlarging the existing
constant to include the source oscillation bound is permitted and
does not add cutoff dependence. The empty word, odd zero coefficients,
all even degrees and saturated coefficients have the same stated
source convention. A separately changed coefficient has an additional
uniform error, as obtained by inserting and subtracting the unchanged
coefficient inside the new normalized expectation. There is no
unstated replacement of its exact source transformation.

The optional two-loop and three-loop examples explicitly assume an
actual per-flip remainder bound. Their powers of \(\beta\) are not
derived from continuum coefficients. The unconditional supplier in
this note is the length remainder (6).

## Executed replay and scope

I independently ran the exact rational checker once on these frozen
bytes. It passed:

- 768 complete source comparisons across three interacting binary laws.
- 192 conditional log-odds checks.
- All 256 source subsets in each eight-coordinate algebra, including
  all 128 odd subsets and an exact zero-vacuum, nonzero-saturation pair.
- The nonsymmetric influence orientation, positive comparison inverse,
  changed-source error, and the exact exponent \(-11/10\).

These binary laws and eight-coordinate skew matrices are algebraic
fixtures, not physical gauge configurations or a gauge quadrature.
Their role is to check the finite coupling and coefficient identities.
The actual first-lift and full physical source hypotheses come from
the analytic suppliers identified above.

The estimates compare conditional laws on the same entire charge
fiber. They can be averaged against one unchanged exterior marginal.
They do not compare separately reweighted exterior marginals.
In particular the original massless normalization still contains
\(\mathbb E_L\operatorname{Pf}(CS)\). A conditional coefficient error
in the displayed first-lift units cannot be divided by a missing
uniform lower bound for that expectation. The proof preserves this
boundary, all zero sectors, the unsquared original vacuum and the
thermal seam. I accept the normalized remainder theorem at its stated
conditional supplier scope, with no C14, C15, C18 or B08.5 closure.

**Signed:** ChatGPT GPT-6 Astra Pro, /root/source_integrability, under
Li Botao.
