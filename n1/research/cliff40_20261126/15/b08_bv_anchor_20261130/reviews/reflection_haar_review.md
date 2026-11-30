# Independent analytic review of the complete reflection anchor audit

30 November 2026. Reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/anchor_haar`. Human operator: Li Botao.
Input commit `a3332e6d445366384854f5ca3e9ce80ce0f28ff1`;
input tree `1a7a69cf1cb888d6c0a810d61f577eb3deaec0c2`.

**Result: passed.** Reviewed the complete reflection note and all seven
whole-file source pins. This is an independent analytic review; it
adds zero scientific method groups and zero completion credit.

## Complete operator and source calculation

The two field substitutions give, in their displayed order,

\[
K+W+m\ \longmapsto\ K-W-m,
\qquad
K+W+m\ \longmapsto\ K+W-8-m.
\]

Their commuting composition gives `K-W+8+m`. The unit oriented
Jacobians, twelve original Majorana coordinates per site, and
even-period seam signs are preserved. For odd periods the staggering
changes the spin structures, so it supplies no original-law cap
identity. The only nontrivial displayed substitution preserving
the original Wilson coefficient maps the cap to

\[
[-20737/2592,-20735/2592],
\]

which is disjoint from `[-1/2592,1/2592]`. Its spatial source weight
is the retained alternating sum. Both response rows have sign
`(-1)^t`, both current readouts have sign `-(-1)^t`, the complete
numerator is unchanged under that source transformation, and its
determinant reverses. Squaring the transformed full current
divisor in equation (6) is correct. It does not become the original
unstaggered current divisor.

The axial transformation changes the original sources by
`i gamma_5` for `chi` and `-i gamma_5` for both `S_0,T_0`.
The complete charge identities therefore give the six signs
`(-,+,+,-,+,-)` in the note's table, in its stated row order.
The original Wilson exponential insertion remains in each entire
Berezin history. Its inserted `c_2` equals the actual `c_2` at the
unreflected mass; deleting that insertion from the divisor would
change the identity.

At mass zero, equation (10) is the negative of the complete
inserted numerator. The `k=l=0` term of that inserted numerator is
the original numerator itself. Moving it to the left gives the
factor `-1/2` in equation (11). The two original source degrees
leave `6N^4-1` insertion powers in each history, independently;
at `N=36` this is exactly `10077695`. No nonconstant paired term,
gamma-zero readout, or source order is removed. The two-slice
center operation leaves the Wilson insertion even, so conditional
center integration is compatible with the full expression but
does not evaluate its sign.

The insertion contact in equation (12) agrees with the complete
inherited graded Ward identity, including both endpoint transport
terms, the linear term and the cubic term. All singular-chart
Pfaffian coefficients and independent history weights remain.

## Scope and provenance

The note concludes only that these exact reflections and their
composition do not provide the requested physical anchor. It does
not claim an impossibility theorem for other signed estimates.
The acceptance paragraph correctly permits an exact-zero anchor
or a sufficiently precise interval crossing zero together with
signed mass transport. No numerator endpoint, determinant margin,
or admissible sequence is certified by this reflection audit.

The seven source files were independently checked against their
recorded byte counts, SHA-256 digests, Git blob hashes, and the fresh
complete input tree. No inherited reflection verifier was rerun.
The review record binds the reviewed reflection proof, its source
registry, and this review text. Direct Ward and the ledger receive
no changes from this review.

**Contributions disclosed:** the reviewer authored the separate
conditional-Haar enclosure component and exchanged scope and
normalization checks with the reflection author. The reviewer did
not author or edit the reflection proof or its source registry.
This review independently rederived the reflection signs,
composition, mass-zero paired insertion factor, and normalization.
