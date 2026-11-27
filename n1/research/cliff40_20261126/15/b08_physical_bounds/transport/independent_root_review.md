# Distinct internal review: physical-scale kernel comparison

27 November 2026, Asia/Shanghai. Human operator: Li Botao.  
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root`.  
Author reviewed: separately tasked `/root/b08_transport_closure`.

**Accepted for the stated real intake and full quadratic source norm.**
This is internal AI review, not external human review or formal
proof-assistant verification. The reviewer assigned the comparison task,
checked constants during development, and requested that the full source
change and moving-parameter chain terms remain explicit. The component
author supplied the proof and verifier.

## Analytic checks

The original normalized kernel, all eighty-one paths and their unreduced
traversal multiplicities agree with the immutable source files. The
unitary-product difference telescopes to `g L_e/2`. On the stated intake,
the extended normalization segment from zero to two has norm at least
one quarter. No excluded portion of the Haar integration is used to
obtain this lower bound on the *parameter* of that integration.

The complete scalar Haar marginal in equation (7) has its exact
normalizer. Its integration by parts gives equation (8); full rotational
symmetry gives equation (9) for all four real directions. The radial
variance bound follows by differentiating the exact expectation identity
(11), retaining its normalization covariance. Its two endpoints are
integrable. The three other variances are bounded by `1/kappa`. With
`rho>=1/4` and `beta>=16`, the largest eigenvalue of the full log-normalizer
Hessian is bounded by `4 beta`. This proves (12) without using a
small-coupling series.

The direct likelihood integration in (14) retains both denominators.
The second difference of the log normalizer is the double integral of
its Hessian; `beta g^2=4` gives the exact exponent `4 L_e^2`. Independent
original gauge bonds multiply the second moments. Unchanged bonds cancel
even when their averaging matrix vanishes.

I checked the unreduced path count: each row has mean length eleven;
the fine-link column count is three straight occurrences plus the eight
incoming/outgoing root-path multiplicities. Its maximum is 435 before
division by eighty-one. Weighted Cauchy--Schwarz therefore gives
`11*(435/81)=1595/27` and the likelihood exponent `6380/27`. This is an
estimate in the full squared fine displacement; the exponent can grow
with the number of changed links. It is not a uniform constant for
unrestricted extensive changes of the input.

Equations (22)--(23) use the norm of the full coefficient function before
the scalar integral. They are valid for signed or complex coefficients
and keep every degree. The mean subtraction is an identity because the
likelihood difference has total mass zero. The changing fine-factor term
has the required `exp(2 sum L_e^2)` coefficient and remains indispensable.

The mixed normalized score (24) contains its scalar covariance contact.
Cauchy--Schwarz bounds half its total variation by
`(1+sqrt(6))*|v|/sqrt(beta)`. The product calculation retains the marks
on every other original bond and their two-coordinate oscillations.
Equation (27) is a partial derivative at fixed original inputs. For
the separately specified family `g(beta)=2/sqrt(beta)` with fixed `U,A`,
differentiating the original exponential gives exactly (27a), and its
additional half-variation price is `L_e/(2 beta)`. The coefficient
`3/2+sqrt(6)` in this family is therefore correct. Further source or
input derivatives are explicitly not discarded.

The full-history cancellation (28) is exact only because the later
normalized gauge transition laws are identical functions of their
retained history. All downstream Majorana factors remain in the complete
source function; they are not assigned positivity. Normalization keeps
the full-history second moment equal to the first-step value, and the
terminal conditional expectation cannot increase it. This requires no
later good-field intake. Genuinely differing later laws require the
separate, uniformly conditional intake stated in the last paragraph;
the proof does not claim that the physical trajectory supplies it.
Two independent copies have the product law and add their exponents.

## Exact replay and its limits

The finalized verifier was read and independently run with

```sh
python3 -I -B verify_physical_scale_kernel_comparison.py --check
```

Observed result:

```text
PASS: 71720 declared exact checks; complete 81-path counts and 4096 source coefficients.
```

The companion receipt identifies the finalized proof, code, certificate
and four imported sources. The replay compares the stored certificate
without regenerating it. Its path tests enumerate the complete original
paths on periods six and nine. The coefficient, normalized-score and
history fixtures use exact finite arithmetic and retain all their
declared states and degrees. Their role is to check algebra; the
arbitrary-volume path identity and continuous Haar inequalities require
the written proof. The test of the moving-input coefficient verifies its
arithmetic; equation (27a) is checked analytically above, not by a
numerical differentiation of a group exponential.

## B08 decision

The proof does not supply the physical fine-action comparison, a
signal-scale quadratic source norm, or coverage of the complementary
fine-link configurations. Fully saturated fixed-input source integrals
already have exact kernel cancellation in the parent. This new result
is useful for complete unsaturated or history-dependent source factors
and for the actual changing-input split; it cannot convert auxiliary
kernel regularity into a determinant lower bound by itself. The
interacting critical mass, physical endpoint signs and admitted
trajectory remain open. No B08 status or Wilson40 change is justified.
