# Folded spin polarization with the original Ward normalization

2 December 2026. Task `cliff40-16`, Issue150, original Wilson–Majorana
B08.3.3, existing PR292. Human operator: 李博滔 / Li Botao.
Contributors: OpenAI ChatGPT GPT-6 Astra Pro, attributed below.
Scientific input: `cd64048bb5eb0a85b91bf3d5ea5d71c5f403c55a`.
Instruction main: `496b64b7c802cf87e13431a8b22630ea45a352a2`.
The publication continues the concurrent parent
`a71504f1fa804ea6d253277eee4e7a2974a13168` and preserves all its files.

Keep the original parameters, clock, partition, source orders, every
gauge and Majorana variable, all four output spinors, every contact,
both thermal orientations and the independent Ward histories:

\[
m=-\frac12,\qquad\beta=4\log N,\qquad
3\mid N,\quad N\ge36,\quad t=N/3.
\]

## Proved original-current relative control

The [complete folded-reader proof](midpoint_folded_ward_bound.md)
retains `G_+=-partial_0^c c_2(t)>0` and the already proved
`W=G_+c_2+(partial_0^c c_1)c_1>0`. Its bounded complete test reader
has, on every ordered transfer pair, the full spinor matrix element

\[
\left[G_+I-(\partial_0^cc_1)
 \frac{\lambda_r^{N/3}-\lambda_s^{N/3}}
 {\lambda_r^{N/3}+\lambda_s^{N/3}}\gamma_0\right]_{ab}
\langle r|T_{\chi_b}|s\rangle.
\]

The real pairing with this reader is exactly the original signed Ward
pairing on the complete adjunction class. Its norm obeys the native bound

\[
\boxed{
\frac{W^2}{c_2}
\le\|\text{complete folded reader}\|_t^2
\le\frac{W[W+(N/6)(\partial_0^cc_1)^2]}{c_2}.}
\]

This follows from the full two-history covariance in the complete
physical parity basis. Every repeated energy and parity class is kept.
The bound needs no positive Ward spin matrix, new signed denominator
premise, cutoff-dependent coupling threshold, or exponential
normalization conversion.

The same proof also gives an exact complete midpoint representation,
its norm in `c_2(N/6),c_2(N/2),c_1(N/6)`, and the actual magnetic bound

\[
\|\partial_0^c\chi^B\|_{N/2}^2
\le\frac{1536}{(N+4)^2}
\left(\frac{N-4}{N+4}\right)^{(N-4)/4}
\le\frac{1572864}{9765625}.
\]

The original-clock fold has the exact complex null pairing with
`gamma_0 partial_0^c chi`. Its complete three-vector Gram therefore
proves a sufficient sign criterion using the **entire** residual:

\[
\begin{aligned}
&\| (\partial_0^c+\tfrac34\gamma_0)\chi^E
 -(\partial_0^c-\tfrac34\gamma_0)\chi^B\|_t^2\\
&\quad-
\frac{\left|\left\langle\partial_0^c\chi,
 (\partial_0^c+\tfrac34\gamma_0)\chi^E
 -(\partial_0^c-\tfrac34\gamma_0)\chi^B
 \right\rangle_t\right|^2}{\|\partial_0^c\chi\|_t^2}
<\frac{9c_2W}{16[W+(N/6)(\partial_0^cc_1)^2]}.
\end{aligned}
\]

All denominators are already proved positive. The complex mixed term
remains intact. **This last inequality has not been proved for the
interacting theory.** The full magnetic interference must have a
sufficient signed lower bound; an unsigned contact estimate alone does
not pay it.

## Two supporting complete-source calculations

[Folded polarization](folded_polarization.md) proves the strict interval

\[
\left|\frac N6\partial_0^cc_1+c_1\right|
<\frac N6G_+-c_2(t)+c_2(N/2),
\]

and the resulting exact opposite-parity balance and variance budget.
They retain the finite-period thermal subtraction. A positive Ward
spin matrix remains a conditional consequence of the stated current
comparisons, not an assumed theorem.

[Native source polarization](native_source_polarization.md) audits the
full parity symmetry at `m=-1/2` and calculates an actual periodic
noncommuting SU(2) background. Its full one-slice Gaussian has two flat
canonical modes. The original magnetic color contraction does not
read those coefficients; the differentiated full density couples them
with exact squared norm `13/32`, or `13/8` for the original summed
incoming-plus derivative. This is a source-placement diagnostic,
not a statement about a gap of the integrated physical transfer.

## Verification and attribution

| Contribution | Author | Distinct mathematical review | Exact primary assertions |
|---|---|---|---:|
| Strict folded interval, complete parity balance and variance | `/root/null_reader_algebra` | `/root/null_reader_review` | 1,424 |
| Original-clock and midpoint folds, full residual Gram criterion | `/root`; relative covariance bound and magnetic constant from `/root/null_reader_algebra`; ordinary three-reader comparison from `/root/null_reader_review` | `/root/transverse_physical_bound` reviews all sections; `/root/null_reader_review` reviews the other authors' sections | 2,988 |
| Native link, magnetic contraction and full density derivative | `/root/transverse_physical_bound` | `/root/null_reader_review` | 157 |

The three distinct primary implementations pass

\[
1424+2988+157=4569
\]

exact assertions. Author receipts have separately executed, byte-identical
replays. Repeated executions, developmental checks, and tests from older
packets are not added to this total. The source manifests contain
20 entries and 14 distinct immutable source addresses and Git blobs.
All are checked by complete byte count, SHA256 and Git-blob hash.

The [independent review](folded_polarization_independent_review.md),
[review audit](folded_polarization_review_audit.json), and
[integration receipt](integration_receipt.json) record the frozen hashes,
precise claim scopes and publication preservation checks. These are
internal AI reviews and exact finite algebra, not external human
refereeing, unrestricted interacting gauge integration or Lean verification.

## Concurrent work and the unchanged scoring gate

The preserved concurrent [signed propagated-current packet](../signed_propagated_current/README.md)
already gives a different ordinary-norm signed bound without a positive
Ward matrix. Its differentiated residual, inward-current comparison,
even electric–magnetic form and compact tests remain separate results.
The new contribution here is the exact adjunction fold, its proved
original-current relative reader scale, and the full residual criterion
with the already positive baseline `W`. No claim is made to invent the
general use of ordinary norms for a signed Ward functional.

The concurrent form's `2^32 N^3/beta` bound concerns its stated even
source and readout. The surviving gamma-zero first-order term and
transfer commutators cannot be substituted for, or omitted from, the
odd residual above. The inward-current bound supplies a positive scalar
at its own cut, not the missing signed residual comparison. The complete
compact reference certificates do not establish the physical logarithmic
coupling family.

The unpaid acceptance remains

\[
P_N(-1/2,4\log N)<0\qquad(3\mid N,\ N\ge36).
\]

B08.3.3 remains open, B08.3.6 receives no duplicate award, and the reviewed
score remains `1012/25=40.48`. Proving the complete unpaid criterion would
give `1013/25=40.52`. No scoring, acceptance, ownership or physical
normalization file is changed.
