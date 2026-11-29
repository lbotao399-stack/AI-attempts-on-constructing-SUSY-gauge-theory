# Limited independent review of the physical-response conclusion

29 November 2026. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/mass_response_29`.
Immutable repository input: `6e6b8a885167a7d4005d531344b4b8f713c34380`.

Reviewed root-authored artifact: `../original_cut_mass_response.md`.
SHA256: `8ccbda402590133d9c6c2597d7f8f69e6a299edbd6c1ed6aadaf31acaa06fab2`.

**Verdict: equations (30)--(31) and their stated physical scope are
correct.** This is a distinct internal AI analytic review limited to
section 5 and its connection to the complete original mass response.
It does not independently certify the cube characteristic polynomials
or replace the separate whole-calculation reviews. The reviewer
authored `complete_integrated_mass_response.md`; this review is not
counted as an independent review of that linked note. Its independent
reviews are supplied by `/root/signed_cut_29` and `/root/acceptance_29`.

## 1. Conditional mass derivative and its sign

At any fixed original gauge field with nonzero full Pfaffian,
the original conditional Gaussian satisfies

\[
\frac{\partial_m\operatorname{Pf}(CD_W(m))}
     {\operatorname{Pf}(CD_W(m))}
=\frac12\operatorname{Tr}D_W(m)^{-1}
=-\langle\Sigma\rangle_{m;U}.
\]

The trace includes every original site, color and spinor position.
It follows by differentiating the entire antisymmetric Majorana
matrix, using `partial_m D_W=I`; the charge-conjugation matrices
cancel inside the full trace. The original source `chi` is a
mass-independent Grassmann polynomial. Quotient differentiation gives

\[
\partial_m\langle\chi(x)\chi(0)^T\rangle_{m;U}
=-\langle\chi(x)\chi(0)^T\Sigma\rangle_{m;U}
+\langle\chi(x)\chi(0)^T\rangle_{m;U}
                         \langle\Sigma\rangle_{m;U}.
\]

This verifies the sign of each term of main equation (30).
The disconnected Wick pairing of the two mass-source legs cancels
the conditional partition derivative. With the original complete
Clifford contraction, the remaining inverse derivative is
`-D_W^{-2}`. Both factors of this square range over the entire
fermion space. Coincident mass insertions are included.

## 2. Restoring the full physical integral

The conditional derivative is not the full normalized gauge
derivative. The unnormalized product differentiates as

\[
\partial_m\left[
\frac{\operatorname{Pf}(CD_W)}{\operatorname{Pf}(C)}D_W^{-1}
\right]
=\frac{\operatorname{Pf}(CD_W)}{\operatorname{Pf}(C)}
\left[\frac12\operatorname{Tr}(D_W^{-1})D_W^{-1}-D_W^{-2}\right].
\]

Dividing by `Z_N` adds the original vacuum normalization derivative.
The result contains both the full conditional response and the
connected source-weighted Pfaffian mass score. Those terms are
displayed with the actual original current and electric-current
rows in equations (6)--(8) of the linked response note.

For positive mass, complete Wilson accretivity makes these ordinary
inverse formulas valid at every original field. At other real masses
only their combined polynomial minor derivative is extended through
kernel strata. The root proof correctly does not claim separate
integrability of the score and inverse-square terms there. The
original oriented Pfaffian is retained at negative mass.

The full cubic breaking source remains part of the original Ward
identity. Differentiating that identity gives

\[
\hat s_i^\Sigma+\hat b_i^\Sigma+m\hat c_i^\Sigma=\hat c_i.
\]

The right side is the explicit bare-mass derivative term, not a
contact between the separated source and probe. It is indispensable
for the `+1` in the original scalar mass response. The linked note
keeps all four- and six-gluino terms in `hat b_i^Sigma`, and states
that its response equations are inherited identities, with no new
acceptance award.

## 3. Original numerator and independent gauge histories

The unchanged original current identities are

\[
s_1=\partial_0^c c_2-2\tau_1,
\qquad s_2=\partial_0^c c_1-2\tau_2.
\]

Therefore

\[
\begin{aligned}
\frac{P}{Z_N^2}
&=s_2\tau_1-s_1\tau_2\\
&=(\partial_0^c c_1-2\tau_2)\tau_1
 -(\partial_0^c c_2-2\tau_1)\tau_2\\
&=(\partial_0^c c_1)\tau_1
 -(\partial_0^c c_2)\tau_2,\\
\hat\delta&=Z_N^2(c_1\tau_2-c_2\tau_1),\\
\mathfrak m&=\frac{P}{\hat\delta}
            =\frac{P}{Z_N^2\delta}.
\end{aligned}
\]

This verifies all normalization factors and signs in main equation
(31). Each scalar factor on these lines has its own complete gauge
integration. Writing the product as a joint integral requires two
independent original gauge histories. Replacing it by a product on
one common gauge field would change the physical numerator.

## 4. Acceptance boundary

Opposite conditional responses at the original separated cut refute
a uniform conditional sign premise. They do not fix the complete
connected gauge response, the derivative of the original Cramer
quotient, or the integrated endpoint numerator. The root proof
states this distinction correctly. It supplies no admissible tuned
sequence, and no new completion credit follows from section 5.

The linked response note is frozen at SHA256
`4169497dcc5505eb419bbf17be8fee37565f5ce734b32d96a77642eaec9c1fcf`.
Its four immutable dependencies, with verified exact Git blobs and
relative local paths, are recorded in `source_registry.json`.
