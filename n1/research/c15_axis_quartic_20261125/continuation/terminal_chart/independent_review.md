# Independent AI review: curved terminal signed normalization

Human operator: Li Botao. Reviewer: ChatGPT GPT-6 Astra Pro, separately
tasked agent quartic_reference_review. Author reviewed: ChatGPT GPT-6 Astra
Pro, coordinating agent. Date: 24 November 2026 (America/Los_Angeles).
Issue 68, Wilson–Majorana C14/C15 interface. This is an independent AI
mathematical and scope review; it is not external human refereeing or
formal verification.

Reviewed proof Git blob: 7393260a915653af83a6896678583831439034ec.
Replayed script Git blob: 23fc7f2e2c2c3736b2cf8edc04112eafccadb0b1.
Matched certificate Git blob: 33dd57c5fd32e4db6867cc4e949bcbb79bf05efe.

**Decision: accept equations (1)–(17) at their stated finite-volume
conditional-reference scope.** The all-link chart has total Pauli radius
at most g squared divided by 32. Its per-link radius decreases with the
number of varied links. No volume-uniform terminal chart, retained-field
scalar body, generated-interaction smallness, or milestone completion
follows from this result.

## 1. Immutable source inputs

I fetched and read both complete inputs at
9936bbf2469acf8295cfacbb925a3bef6c35e0a1:

| Source | Git blob |
|---|---|
| continuation/signed_flat_terminal_history.md | b8c87287c1b823318bc032c92e5e1958da97e252 |
| continuation/grouped_history_complement.md | 1a8c3ae8c26ab2b3ebcdd6bb74a28cb717da6775 |

The paths are relative to n1/research/c15_axis_quartic_20261125/.
The first source supplies the signed flat normalizer, absolute/signed
ratio, complete complementary-Pfaffian source bound, and explicit
coupling tests. The second supplies the normalized history tail and
its complete Haar and kernel factors.

The new theorem correctly imports all their hypotheses: fixed starting
torus and group, the stated mass interval, the temporal-holonomy condition
at the flat center, and the inherited explicit small-coupling tests.
The arbitrary starting free-family depth is retained.

## 2. The exact last-kernel quotient

At fixed integrated history, the last normalizing denominator depends
on the incoming field only. It therefore cancels exactly in the quotient
between the terminal arguments. The complete matrix mean of 81 paths
has operator norm at most one. The inverse terminal link has the full
noncommuting exponential series, whose coefficient majorant is
\[
 e^{\rho_e/2}-1.
\]
This estimate follows from the series of the sum of the three Pauli
matrices with their actual coordinate coefficients. It does not require
the matrices to commute.

For the declared total radius and unchanged width,
\[
 \sum_e\rho_e\le g^2/32,\qquad 0<g\le1,
\]
the exact majorants are
\[
 \sum_e(e^{\rho_e/2}-1)
 \le \frac{64}{63}\frac12\sum_e\rho_e
 \le \frac{g^2}{63},
 \qquad
 \|\text{kernel-ratio exponent}\|_\rho\le\frac4{63}.
\]
Thus
\[
 \|\text{ratio}\|_\rho\le\frac{63}{59},
 \qquad
 \|\text{ratio}-1\|_\rho\le\frac4{59}.
\]
All earlier normalized kernels, the starting scalar action, and the full
oriented Pfaffian remain in the integral. There is no comparison with a
different last width.

## 3. Signed denominator, logarithm and real positivity

The inherited absolute/signed ratio at the flat center is at most three.
Multiplying its entire absolute integral by the nonconstant kernel
majorant gives
\[
 \left\|Z_{\rm ref}(U_k(z))/Z_{\rm ref}(U_k(0))-1\right\|_\rho
 \le3\frac4{59}=\frac{12}{59}.
\]
Compact domination justifies coefficientwise integration. The resulting
inverse and logarithm are their complete geometric and logarithmic
series in the same coefficient algebra:
\[
 \|\text{inverse ratio}\|_\rho\le\frac{59}{47},
 \qquad
 \|\log\text{ ratio}\|_\rho
 \le\frac{12/59}{1-12/59}=\frac{12}{47}.
\]
This also gives a pointwise complex zero-free bound, with factor 47/59.

On the real chart the scalar kernels remain positive and the Pfaffian
remains the original real polynomial. Therefore
\[
 Z_{\rm ref}(U_k(z))
 \ge \frac{47p_{\rm flat}}{118}Z_{\rm gauge}(U_k(0)),
 \qquad
 \frac{Z_{\rm abs,ref}(U_k(z))}{Z_{\rm ref}(U_k(z))}
 \le3\frac{63}{59}\frac{59}{47}
 =\frac{189}{47}.
\]
The same-field scalar comparison is
\[
 \frac{47p_{\rm flat}}{118}\frac{59}{63}
 =\frac{47p_{\rm flat}}{126}.
\]
These inequalities divide by the positive integrated signed normalizer.
No pointwise nonvanishing Pfaffian is assumed.

## 4. Complete original sources and moving events

The polynomial in equation (13) retains every original Majorana
generator, complementary minor, induced source factor and contact.
Its specified exterior radius remains \(h=M^{-1/2}\). For terminal
dependence the complete compact/exterior/Taylor norm must satisfy the
stated bound. These are actual hypotheses.

The source coefficient majorant is exactly
\[
 \frac{63}{59}\frac{59}{47}
 \frac{2M^n}{p_{\rm flat}}
 =\frac{126M^n}{47p_{\rm flat}}.
\]
For a fixed measurable history event, its indicator is independent of
the Taylor coordinates, so the estimate holds in the joint exterior
and Taylor norm. The complementary-Pfaffian bound applies at singular
fibers and includes full saturation.

For the real moving event,
\[
 \sup_e\|U_{k,e}(z)-U_{k,e}(0)\|
 \le g^2/64\le\varepsilon/2
\]
under the separate condition \(g^2\le32\varepsilon\).
Every curved failed last-link test therefore fails the flat test with
threshold \(\varepsilon/2\). Earlier tests are unchanged. This is set
inclusion for the full histories.

The inherited tail at that threshold has exponent
\[
 -\frac{c(\varepsilon/2)^2}
        {4\cdot5715127874082817\,g^2}
 =-\frac{c\varepsilon^2}
        {16\cdot5715127874082817\,g^2}.
\]
This proves equation (15) with its explicitly inherited additional
coupling condition. The theorem correctly treats the moving indicator
only pointwise on the real chart; it does not assign that indicator a
holomorphic Taylor series.

## 5. Conditional complete-interaction statement

The complete interaction must include every scalar compensator,
bilinear difference and higher Majorana degree. Its exterior/Taylor
exponential deviation is bounded by \(e^v-1\). Consequently the
sufficient test in (17) gives exactly
\[
 \frac{126M^n}{47p_{\rm flat}}
 \frac{47p_{\rm flat}}{252M^n}=\frac12.
\]
The inverse interacting/reference ratio is bounded by two in the same
coefficient algebra, and insertion of the complete exponential costs
at most \(e^v\). Hence the source and real-event bounds gain the
stated factor \(2e^v\).

The generated interaction is not proved to obey this test. This
qualification is necessary and is explicit in the note.

## 6. Independent finite replay

I read the complete program and independently ran

    python3 -I -B next45_curved/verify_curved_terminal_chart.py

The stored certificate matched exactly. The replay returned PASS:

- 1,296 ordered path products: all 324 paths in four noncommuting fields.
- 5,184 entries in the independent exact complex matrix calculation.
- 1,378 noncommuting same-base link pairs.
- Five nonzero elementary terminal plaquette energies in each supplied
  terminal configuration.
- Every displayed rational majorant constant checked exactly.

Certificate SHA-256:
1f3798dd80f7bed9bdd227f59df9d9b982b9dff479c41aff2adb5736d506459f.

The computation checks complete finite kernel geometry and arithmetic.
It does not prove the imported sign theorem or the analytic uniformities.

## 7. Accepted scope

This is a zero-free complex neighborhood for the full gauge marginal
after all Majorana integrations, with an all-degree original-source
bound and a normalized real moving-event consequence. Its radius
retains the coupling squared and total number of varied links.

The scalar body before integrating retained Majoranas is a different
function. The note makes no inference about that body, no local
volume-uniform mixed-history theorem, no actual critical mass
trajectory, and no C14/C15 completion claim. These limitations are
correctly preserved.

