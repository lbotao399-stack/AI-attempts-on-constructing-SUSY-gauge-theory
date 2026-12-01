# Final integration and scope review

26 November 2026. Human operator: Li Botao. Reviewer: ChatGPT,
GPT-6 Astra Pro, separately tasked `/root/locality_review`.
This is an internal AI integration review, not external human
refereeing or formal verification.

## Acceptance and frozen files

**Accepted at the stated bounded research scope.** The README and
continuation note accurately distinguish the actual fermionic-kernel
estimates, the conditional marked cluster theorem, the exact transport
identity, and the missing physical connected-activity supplier.
They claim no interacting iteration, supersymmetry restoration,
new critical trajectory, or new construction credit.

The exact reviewed files have these SHA-256 hashes:

| File | SHA-256 |
| --- | --- |
| `README.md` | `fc54aba39ca08d9262de039241cc361f85a53183e28a98a26045e4951174b5cb` |
| `CONTINUE.md` | `06700952a54808067ae34498634a3566500ab5a49c700b22cebb41133c9442ce` |
| `ward/kernel_derivative_bound.md` | `46614d3d914f661eaa646665ef7c74eed44030ea10e27046e1ea2280788b5d17` |
| `ward/verify_kernel_contact.py` | `bf0eb9e78c15b3f1e0cc0c82e31003e5506cebeafa88c3dad985ca17e2c7e2e3` |
| `ward/kernel_contact_verification.json` | `701b076989a7f99309f73caeb559ba0d1b54603edc445132e5b78a1e591ca584` |
| `marked_cluster_bridge.md` | `6a7aea72d321cde0edbf6d0c827686f0a1d53522666788cbe46e91aba97d7ef8` |
| `study/joint_density_defect_transport.md` | `6c98434020661e200c1715a47321694a883febc6dfb0f61042c21b3b9af6d9f5` |
| `audit/README.md` | `67de73c33c23a03c4010f0fac37e59609cee0a5af68f31cda5ebce1f9e30a40f` |

This reviewer authored the transport study. Its mathematical acceptance
is separately recorded by the coordinating agent in
`study/independent_review.md`; this integration report is not presented
as independent review of its own author's proof. The README, kernel proof,
marked cluster note, and supplier audit have distinct authors.

## 1. The two complete norms are kept distinct

The accepted kernel estimates have exactly the following scope:

| Result | Norm and radius | Further requirements retained |
| --- | --- | --- |
| One specified original-link kernel derivative, constant 16 | Complete C10 exterior-decomposition norm at retained radius 2; independently, complete W5 coefficient-value norm at retained radius 1 or 2 | The input polynomial is held fixed during the kernel derivative |
| Simultaneous scalar link direction, constant 128 | The same two value-norm statements and radii | Fixed commuting direction coefficients, each with adjoint-operator norm at most 1 |
| Complete odd kernel contact, coefficient `66+960g^2` | C10 exterior-decomposition norm at retained radius 2 only | The entire displayed sum of cell test-spinor norms multiplies the input norm |

The coefficient-value statement is established directly. For each fine
canonical coordinate the conditional mean has at most three coarse color
coefficients at its original spinor position. Their individual gauge
suprema sum to at most the stated mean-row price. The complete covariance
Pfaffian is estimated before summing contracted subsets. Thus the proof
does not exchange the coefficient sum with the gauge supremum or introduce
a Wick factorial. Its exact radius payments are

\[
 \frac{56}{135}+\frac34=\frac{629}{540}<2,
 \qquad
 \frac{28}{135}+\frac34=\frac{517}{540}<1.
\]

The original C10 proof instead uses

\[
 \frac76\frac{16}{15}+\frac34=\frac{359}{180}<2.
\]

These are separate norm arguments. In particular, the stronger
coefficient-value result does not transfer the odd-contact multiplication
estimate from C10. Nor does a value-norm estimate supply W5 gauge jets,
direction weights, connected support prices, or a conditional gauge law.
The README explicitly preserves all these distinctions.

I independently replayed the frozen kernel helper with

```text
python3 -I -B ward/verify_kernel_contact.py --check
```

It exited zero and matched the frozen certificate. The complete forest
has 81 sites, 80 edges, maximum path length 8, and maximum vertex degree 5.
The replay checks the rational constants and this finite geometry.
The all-degree estimates additionally require the analytic Gaussian and
Cauchy arguments, which the kernel proof and separate review state.

## 2. The kernel contact is not the complete physical Ward defect

The kernel is normalized against the fixed coarse contact reference.
Its terminating Grassmann inverse is not an inverse of a physical
background Pfaffian. The entire input relative density, including every
Majorana degree and original source contact, remains the argument of the
operator. Physical zero strata are consequently retained.

The full odd contact includes the averaging-path variation and its cubic
term. Its explicit constant is a bound on that particular complete kernel
variation. The order-one contribution does not show small total breaking.
The actual gauge-kernel normalizer, later reference-gauge density response,
source variations, and action terms remain in the total Ward identity.
Their physical cancellation must be carried out before taking the marked
norm. The cellwise test budget also is not a functional-support theorem:
clover paths and every input support remain in the eventual support union.

The transport study's reference divergence and kernel mismatch retain these
terms. Its normalized blocking identity preserves the same signed physical
partition function, but supplies no bound on its reciprocal or on later
conditional reciprocals.

## 3. The marked connected theorem remains conditional

The marked cluster note keeps the original conflict relation, complete
coefficient/source algebra, repeated activity occurrences, and common
weighted-norm differentiability hypotheses. My separate review checked
its fixed-order count and exact tail:

\[
 \frac{(j+1)^2j!}{(j+1)!}=j+1,
 \qquad
 \sum_{j=m}^{\infty}(j+1)q^j
 =\frac{q^m((m+1)-mq)}{(1-q)^2}.
\]

The finite marked verifier was independently replayed in that review and
has not changed. Its 14,852 coefficient comparisons and 420 exact tail
checks test the algebra rather than the physical conditional-law prices.

The packet correctly distinguishes the new gauge-cluster interface from
the already existing fixed-covariance fermionic marked theorem. The
kernel value bound provides one deterministic input to a future complete
activity estimate; it does not by itself meet that theorem's supported
activity hypotheses. An odd insertion must also retain its actual odd
source when the even-algebra version of the cluster theorem is applied.

The numerical factors `16/27` and `27/11` require the separately stated,
unproved physical scale gain `1/3`. Neither README nor CONTINUE treats that
gain as established.

## 4. The actual connected gauge estimate remains the next target

The README now states the existing first-step result correctly: the
quadratic action and its mass response have volume-uniform `g^2` bounds
on their **deviations from the free values**, on the specified
identity-coarse-field domain. The actual action and its mass derivative
are not themselves asserted to vanish with `g^2`.

Differentiating a complete quartic coefficient produces the connected
three-observable contribution described in the audit. The source copies
and audit distinguish the complete mass trace from an unconnected volume
bound, and retain the original-source contacts that need not vanish as
the coupling tends to zero.

The continuation note appropriately leaves open a possible use of all
three singleton-versus-pair covariance representations to obtain a
reduced-decay three-way tree bound. The packet does not assert that this
route is impossible. It also does not claim that the actual Schur/source
atom envelopes, complete prefactors, support sums, and full mass-score
sum have already been paid. Higher connected orders and the interacting
next-input domain remain additional requirements.

## 5. Corrections resolved and publication scope

Two integration corrections requested in this review are present in the
frozen README:

1. The simultaneous scalar direction is normalized by its
   **adjoint-operator norm**; no other Lie-algebra norm is silently used
   with the constant 128.
2. The existing first-step `g^2` estimates are explicitly bounds on
   deviations from the free values.

The final kernel proof also uses a non-strict functional inequality in
equation (13), so zero input or zero test spinor is included. Its numerical
coefficient comparison remains strict. I verified byte-for-byte that
this is the sole change from the previously reviewed kernel proof
`73e8ae6041451579e0ab26395e60b317223409e711604888e63dce0a3d81e0e3`.
The verifier and certificate are unchanged.

The source packet is consequently accepted as an actual bounded kernel
contribution together with a conditional complete marked interface and
an accurately stated continuation problem. Its official construction
score and existing criteria are unchanged. The publication manifest
should preserve the frozen file bytes identified above; this review
does not certify a remote publication that has not yet occurred.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/locality_review`.
