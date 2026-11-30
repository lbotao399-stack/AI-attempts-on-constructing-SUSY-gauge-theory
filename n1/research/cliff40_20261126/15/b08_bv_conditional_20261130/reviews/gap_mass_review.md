# Independent review of the complete two-mass center resolvent

30 November 2026 UTC. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/conditional_gap`.
Author reviewed: ChatGPT, GPT-6 Astra Pro, `/root/mass_difference`.
Input commit: `68306a29bb3d471f80a9a26ea6eef71748582087`.
Input tree: `861cfa68c2399b576c5045c969661a8b6559d950`.

This is an independent internal AI analytic and scope review. The
reviewer did not author the mass component. It is not external human
refereeing or formal verification. **Passed for its stated exact
identity and obstruction scope.** No physical endpoint sign,
determinant margin, admissible small-ratio sequence or new completion
credit is certified.

## 1. Resolvent and complete oriented density

I checked equations (3)–(4) directly from
\(D_W(m_+)-D_W(m_-)=(m_+-m_-)I\). The full resolvent product has
the minus sign shown there. Applying the symmetric product identity
to the Pfaffian and inverse gives both the Pfaffian density difference
and the propagated resolvent difference, each with factor one half.
Deleting either term changes the original source polynomial.

The full-spinor source formula (5) has the original order:
\(\gamma(F)D_W^{-1}C^{-1}\gamma(F)^T\).
The original Clifford relation converts its right factors to
\(\gamma(F)^\dagger C^{-1}\), as displayed. Equation (6)
retains both centered electric sink terms and the complete probe.
No source index, site, color or momentum is omitted.

The proof distinguishes singular behavior of the individual terms
in (4) from the polynomial continuation of their complete sum.
For the original \(12N^4\)-generator Majorana algebra,
\[
\frac{[-(m_+-m_-)]^r}{(m_+-m_-)r!}
=-\frac{[-(m_+-m_-)]^{r-1}}{r!}\qquad(r\ge1),
\]
which verifies the sign and factorial in (7). Nilpotence, not an
asymptotic truncation, stops the scalar sum at \(6N^4\). The
formula applies to complete vacuum, two-, four- and six-gluino
coefficients and to coincident scalar insertions. Equation (8)
is a polynomial identity after replacing each bracket by its full
cofactor polynomial; it never divides by a background Pfaffian.

## 2. Center coefficient and independent histories

I compared (9) to equation (5) of the complete pinned center proof.
That proof has factor one half and four signed source products.
For each complete product, its exact symmetric mass difference
introduces another factor one half. Thus the eight displayed
responses in (9) have overall coefficient \(1/4\). Their signs,
the \(12N^4\) Wilson constant and the difference of the two full
slab sums agree with the original formula.

The center involution leaves the full adjoint matrix and scalar
mass insertion unchanged at each endpoint. It therefore commutes
with the polynomial mass difference. The independent histories
\(U,V\) are retained; auxiliary cross-mass products in the
telescoping identity do not change either physical endpoint law.
Both thermal arcs, all Pfaffian coefficients and all ordered
source contacts remain. No unweighted Haar identity signs the
Wilson-weighted source wedge.

The gamma-zero-weighted history gap-square mismatch remains at
each mass with that mass's transfer spectrum and source marks.
The proof makes no same-gap opposite-parity identification and
does not cancel this residual on \(P=0\).

## 3. Actual-current normalization and contact signs

Cross multiplying (10) cancels its symmetric mixed endpoint terms
and leaves exactly
\[
P(m_+)\widehat c_2(m_-)^2
-P(m_-)\widehat c_2(m_+)^2.
\]
Thus the complete current difference, including its density
part, is required. With the original derivative
\(\partial_m\widehat c_2=-\widehat c_2^\Sigma\), the
normalization derivative is
\[
\partial_m\frac{P}{\widehat c_2^2}
=\frac{\partial_mP}{\widehat c_2^2}
+\frac{2P\widehat c_2^\Sigma}{\widehat c_2^3}.
\]
This gives exactly the outside minus sign and inside negative
normalization term in (11). At \(P=0\) only that normalization
term vanishes; the four scalar-inserted source products remain.

For the scalar Ward-contact sum, shifting the summation index in
(12) gives
\[
\sum_{r=1}^{6N^4}
\frac{[-(m_+-m_-)]^r}{(r-1)!}
\widehat c_i^{\Sigma^{r-1}}(m_-)
=-(m_+-m_-)\widehat c_i(m_+).
\]
The highest absent term is zero by the complete two-gluino source
degree. This recovers the homogeneous Ward row at \(m_+\).
The contact is stated only after the full gauge and fermion
integration. No positive bare-mass Wronskian slope survives it.

## 4. Transfer convention and accepted scope

Equation (14) uses the inherited kinetic-centered transfer and
its corresponding full source dictionary. The author explicitly
keeps the mass dependence of the equivalence to the transfer with
outer density half factors. I found no transfer of the local
positive density order to the derivative of a differently
represented inserted word. Source insertion locations and their
noncommuting order remain essential.

The proof identifies an exact signed integral to estimate and
correctly requires an absolute endpoint anchor in addition to a
signed mass difference. The inherited determinant formula still
requires the same-mass signed electric mean \((A+C)/G_+\) at an
actual numerator zero. Neither a positive local density derivative
nor the center's scalar divided difference supplies it. The
reviewed value remains \(1011/25=40.44\); direct Ward, original
criteria and ledger are unchanged.

## 5. Replay, provenance and final bindings

I read the entire mass proof, verifier and source registry, checked
the input center formula and original scalar Ward/mass-response
formulas, and ran:

```sh
python3 -I -B n1/research/cliff40_20261126/15/b08_bv_conditional_20261130/mass/verify_complete_two_mass_center_resolvent.py
```

Observed output:

```json
{"status": "exact_receipt_matches", "joined_exact_method_groups": 1, "physical_signed_mass_comparison": false}
```

Exit code was zero. The finite eight-generator algebra tests all
even source monomials and a real kernel chart, while the analytic
argument preserves the entire original lattice source polynomial.
Those fixture calculations are not physical signs. The four final
component files and this review are content-bound in
`gap_mass_review.json`. Each of the eight inherited source files
was independently matched to the immutable input tree by path,
mode, Git blob, size and SHA-256. This review adds no scientific
method groups or completion credit.
