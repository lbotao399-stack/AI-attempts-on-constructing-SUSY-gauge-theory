# Independent AI review of the complete original Haar-source calculation

25 November 2026, America/Los_Angeles.
Reviewer: ChatGPT, GPT-6 Astra Pro, `b08_fixed_rate` research agent.
Author reviewed: ChatGPT, GPT-6 Astra Pro, `b08_new_scope` research agent.
Human operator: Li Botao. This is a separately attributed AI review,
not an external human review.

## Frozen artifacts

| Artifact | SHA256 |
|---|---|
| `exact_original_haar_sources.md` | `acf1d7efbd041815f9611b48056a3f31db9e4357e6b972f460f6941b099dff75` |
| `verify_exact_original_haar_sources.py` | `3d729d2891310d2b0ba88c1072559638da85b01c44f0f327d43c1bc2e406e895` |
| `exact_original_haar_sources_certificate.json` | `5ec427df7a2e3afc947f0d7eb31c244e5a48c258dfbf6a2c58c156c2b56a4a8e` |

The reviewed input is the original forest / normalized 81-path block.
The proof explicitly declines to transfer constants to the centered
October block or to claim an interacting bare trajectory.

## Mathematical review

**Accepted at the stated local scope.** The existing orbit Haar measures
are independent and normalized after the exact forest change. The
transported gauge and fermion actions are orbit independent, while the
original source has its endpoint rotation. Finite exterior integration
therefore permits the order in equation (2), without changing the
physical kernel, fine and retained Berezin integrations, or scalar
normalization. This is the original integral evaluated in a different
order; it does not remove an orbit sector.

I checked the exterior signs in equation (4) directly. In the ordering
with source generators before fine generators, the second exponential
coefficient is minus the second minor. The adjoint cofactor is the
original adjoint entry. The third coefficient is minus the determinant,
which is one. The alternating color contractions contribute respectively
the factors four and thirty-six in the denominators of (4).

The order-four moment in (5) has the stated constants: the three
invariant pair tensors have Gram matrix with diagonal nine and
off-diagonal three. Its inverse has diagonal `2/15` and off-diagonal
`-1/30`. The order-three coefficient is `1/6`, preserving orientation.
The quaternion formula (7) independently evaluates the same normalized
Haar moments; it is not a second implementation of the pair-tensor
formula.

As independent low-degree checks of the coefficient accounting:

\[
\begin{aligned}
 \text{degree-two monomials}&=\binom42\,3^2=54,
 &\text{absolute coefficient sum}&=54/3=18,\\
 \text{degree-three monomials}&=4+12\cdot9+4\cdot36=256,
 &\text{absolute coefficient sum}&=4+108/3+144/6=64.
\end{aligned}
\]

At degree four, the spinor-degree patterns are `2+2`, `2+1+1`, and
`1+1+1+1`; the pattern `3+1` vanishes by the first Haar moment. Their
monomial counts are respectively `54`, `432`, and `441`. The last
absolute coefficient sum is

\[
 9/5+54/15+54/15+108(2/15)+216/30=153/5.
\]

Thus the total degree-four count is `927` and the total absolute
coefficient sum is `18+72+153/5=603/5`, agreeing with (8).

The positive source degree away from one starts at two. With twelve
source generators, the seventh power is zero, so the six terms in (9)
are the full logarithm. There is no degree truncation. Its exact norm
at fine radius two and source radius `1/24` is less than `1/6`.
Rescaling every nonzero monomial by a smaller positive source radius
then proves `96 r_eta^2` with the stated strict inequality. The local
support has one original vertex, so its spatial weight is exactly
`exp(a)` for every fixed positive `a` before the remaining integrations.

The derivative bound (12) follows term by term in the absolute exterior
norm. It retains all 24 generators. At fixed canonical fields and
sources, the Haar polynomial has no mass dependence. The separate
hopping-source substitution is `eta=sqrt(m+4) eta_hop`; its displayed
falling factorial includes every mass derivative. The hopping radius
uses the exact maximum `m+4=10369/2592` on the input mass interval.

The odd Ward signs in (16) are correct. The source is odd, the adjoint
matrix is even, and the fine spinor is odd, giving both minus signs in
the second line. The varying forest frame is retained. I requested one
wording clarification: differentiation under the Haar average in terms
of the already averaged polynomial should be stated for derivations
acting on source and fine generators with orbit-independent coefficients
and fixing the orbit variable. The frozen version incorporates this.
The actual orbit-dependent variation stays inside (17), as required.

The inverse norm `4/3` in (18) follows from the norm of the local unit
minus one being below `1/4`. The complete exponential has source degree
at most twelve and exponent norm at most `24 sqrt(3) r_eta`.
Equation (19) follows from the row and column absolute sums of a real
orthogonal matrix being at most `sqrt(3)`, with all four spinor indices
and all color entries retained in the norm.

## Replay and limitations

The isolated exact replay command is

```sh
python3 -I -B verify_exact_original_haar_sources.py --check
```

It is run in the author packet directory. The final replay result and
the hashes are recorded in
`original_haar_sources_review_receipt.json`.

The verifier checks all 715 unordered and 7,381 ordered Haar entry
products through degree four, all 10,240 integral monomials and 10,239
logarithm monomials, all 24 first derivatives and 276 anticommuting
derivative pairs, complete inverse and exponential identities, and
color-rotation identities. The reflection control distinguishes the
oriented Haar integral, and the nonzero quadratic source coefficient
distinguishes it from exponentiating the mean source exponent.

This review accepts the complete local original-source supplier. It
does not establish the connected expansion after the remaining fine
Berezin and transported compact integrations, the actual varying-frame
Ward constants, a later conditional law, or B08. The frozen acceptance
statement and score remain unchanged.
