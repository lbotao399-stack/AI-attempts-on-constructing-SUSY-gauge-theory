# Independent review of the complete conditional-Haar enclosure

30 November 2026 UTC. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/anchor_reflection`.
Reviewed author: `/root/anchor_haar`.
Input commit: `a3332e6d445366384854f5ca3e9ce80ce0f28ff1`.
Input tree: `1a7a69cf1cb888d6c0a810d61f577eb3deaec0c2`.

**Disposition:** the analytic enclosure and its exact finite replay pass.
The enclosure is symmetric about zero. No physical sign, anchor,
same-mass endpoint bracket, determinant margin, or admissible small-ratio
sequence is established. This review adds zero primary method groups,
zero diagnostic groups, and zero completion credit.

## 1. Review independence and complete inputs

The reviewer authored the separate reflection audit. Before reviewing
the frozen Haar component, the reviewer independently derived and sent
the author the complete source constants `96`, `24N^3`, and `48`, the
cofactor exponent, and the center-exchange factor. The reviewer requested
the clarification that a sufficiently narrow anchor enclosure, including
an exact zero, can suffice for signed endpoint transport. These
contributions are disclosed. The reviewer did not author or modify the
Haar proof, verifier, receipt, or provenance file.

The whole Haar proof and verifier were read. All eight inherited source
files were independently checked against the fresh complete input tree,
including their mode, Git blob, byte count, and SHA-256. Their whole-file
contents retain the original current normalization and source dictionary.
No inherited scientific verifier was rerun or recounted by this review.

## 2. Analytic checks

The original Wilson action is

\[
\frac{S_W}{g_N^2}
=\beta_N\sum_p(1-x_p),\qquad
\beta_N=4\log N.
\]

Each complete history has \(6N^4\) plaquettes; the two retained
four-slab sets contain \(24N^3\) plaquettes altogether. The exact
center changes retain both electric boundary slices, all four clover
leaves, the full magnetic terms, the probe at zero, and both independent
histories. The sum and difference contributions each initially carry
\(1/4\). A center change maps the complete source-symmetric integral
to the complete source-antisymmetric integral, including both minus
signs; it does not cancel either integral. Their equality gives the
\(1/2\) coefficient in the proof's equation (2).

The original four directional hopping pairs are unitary, including the
temporal seam, so \(\|D_W(m)\|\le8+|m|\). The complete
\(12N^4\)-dimensional skew matrix has \(6N^4\) singular-value
pairs. The operator norm of its entire oriented two-source Pfaffian
cofactor matrix is bounded by

\[
(8+|m|)^{6N^4-1}.
\]

This is an operator bound, not an entrywise bound multiplied by an
omitted fermion dimension. The polynomial cofactor matrix extends it
through all singular charts. The proof does not separately bound a
divergent inverse, change the Pfaffian orientation, or replace the
original signed source by an absolute Pfaffian.

The full four-spinor Clifford trace contracts all six curvature planes.
With the original four-leaf curvature normalization,

\[
\sum_c|F_{\mu\nu}^c|^2\le4,
\qquad
\sum_c\operatorname{tr}
 [\gamma(F^c(0))^\dagger\gamma(F^c(0))]\le96.
\]

For either complete electric or magnetic centered source, the full
spatial row and its two disjoint time slices give

\[
\frac14(48N^3+48N^3)=24N^3.
\]

The two original readout matrices have operator norm one. Thus the
four complete fixed-field readouts in the proof's equation (10) obey

\[
\sqrt{24N^3}\sqrt{96}\,(8+|m|)^{6N^4-1}
=48N^{3/2}(8+|m|)^{6N^4-1}.
\]

There is no additional four-spinor trace factor: the trace is already
included in both full coefficient-row Frobenius norms. These are complex
modulus bounds. Reality is invoked only for the fully integrated
physical numerator.

The retained common Wilson exponential and sinh satisfy exactly

\[
e^{-24\beta_NN^3}\sinh(24\beta_NN^3)
=\frac{1-N^{-192N^3}}2.
\]

Combining the original \(1/2\), all four source products, and normalized
Haar mass one gives the complete-law numerator bound

\[
|P|\le2304N^3(8+|m|)^{12N^4-2}
(1-N^{-192N^3}).
\]

The denominator is precisely the inherited lower bound for the actual
\(Z_Nc_2\), at the same mass. Squaring its inverse supplies
\(N^6\), the exponent \(2(2200N-6800)N^3\), and the power
\(128(N-3)N^3\) of \(4\log N\). Hence the normalized
\(N^9\) prefactor and all four displayed \(N=36\) exponents

\[
20155390,\qquad6755788800,\qquad197074944,\qquad8957952
\]

are correct. Neither a vacuum normalization nor a reference-field
signal enters this division.

## 3. Independent read-only replay

From the repository root the reviewer executed

```sh
python3 -I -B n1/research/cliff40_20261126/15/b08_bv_anchor_20261130/haar/verify_complete_conditional_haar_anchor_enclosure.py
```

The process exited zero, reproduced all **1127** exact checks, and
matched the frozen receipt without rewriting it. Receipt SHA-256:

`5db658ee0dafb9894b555d645fc559311b7369a921423e4f253a227085ce3f17`.

The replay verifies the complete Clifford identities, four-center
algebra, full clover parity and geometry, exact constants, input pins,
and period substitution. The singular-chart operator inequality is
an analytic argument reviewed above. The script does not evaluate an
interacting Pfaffian tensor or the remaining continuous signed Haar
integral. Its formal source variables are algebraic placeholders and
are not represented as physical samples.

## 4. Scientific scope

The resulting interval contains zero. Its radius gives no orientation
of the four-term electric-magnetic source brace against the retained
Wilson sinh. The two original gamma-zero weights, both independent
histories, both thermal arcs, and their gap-square mismatch remain.
All paired Wilson, scalar, and cubic source contacts remain in the
unchanged Ward dictionary.

An exact zero or sufficiently narrow complete anchor enclosure could
be useful with signed two-mass transport. This particular enclosure
does not establish such control. Bare \(m=0\) is an evaluation point
and is not selected as the physical critical prescription. The
reflection audit's complete paired Wilson-insertion defect also
remains signed and unevaluated.

The whole analytic enclosure is one method group in its author's
component. Its use of inherited center, normalization, and reflection
identities adds no separate group. This independent review adds none.
The reviewed value remains \(1011/25=40.44\); direct Ward, the ledger,
and the original acceptance conditions remain unchanged.

The companion JSON binds every file in the frozen Haar directory and
this review prose by byte count, SHA-256, and Git blob.
