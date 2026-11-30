# Complete two-gap transition bounds and propagated commutators

29 November 2026, America/New_York. Human operator: Li Botao.
Actual AI system: ChatGPT, GPT-6 Astra Pro.
Task cliff40-15, [Issue149](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/149),
original Wilson–Majorana B08.3, independent BV/QME line.

Input: [PR238](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/238),
commit d2523fc3f19e31023578dde473d782831036443c,
tree 8f6df1afea6e9bf41b6636f923acabc8a212c36f.
Explicit stack base: work/149-bv-electric-row-20261129.

**Result:** complete actual-current transition-moment and low/high-gap
bounds, a sharper integrated magnetic bound, and exact full-density
ordered commutator kernels with explicit coefficient bounds.
No positive shifted-square band margin, comparison in the actual
electric norm, signed physical numerator bracket, determinant margin
or original admissible small-ratio sequence is certified.
Reviewed score remains **1011/25=40.44**. Target40.45 is not established.
No milestone, ledger, criterion or direct Ward history changes.

## 1. The unchanged Gram and its complete transition weights

The family remains

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad |m|\le1/2592,
\quad\beta_N=4\log N,\quad J=\lceil64\log N\rceil-2.
\]

For the full physical transfer eigenvalues \(r>s>0\), the inherited
transition gap is \(E=\log(r/s)\). The exact paired weight on each
complete middle source is

\[
\boxed{\frac12(rs)^{t-1}(r^2-s^2)(r^t-s^t).}
\]

All common-momentum states, both arcs, both electric boundary pieces
and every contact remain. Equal-eigenvalue transitions have zero
derivative and retain their complete ordinary-current contribution.
Every product of readouts retains independent momenta and histories.
The exact complete-source square identity on any transition interval is

\[
A+C=
-\partial_0^c
\langle\chi^E+\chi^B/2,\chi^E+\chi^B/2\rangle_t
-\frac14[-\partial_0^c\langle\chi^B,\chi^B\rangle_t].
\]

The identity includes all electric–magnetic interference.

## 2. Transition moments at the original actual c2

[Complete derivation and tail bounds](bands/complete_actual_two_gap_bounds.md).
For every real\(0\le q\le t-1\), the full original current satisfies

\[
\boxed{
\frac{\displaystyle\sum_{a,r,s}
 |\langle r|T_{\chi_a}|s\rangle|^2r^{t-2}s^{N-t-2}
 e^{q|\log(r/s)|}}
 {N^3Z_Nc_2(t)}
\le e^{3qN^3(2240+64\log\beta_N)}.
}
\]

The proof uses both complete short-source inverse moments and the
bilateral Jensen bound in the same source measure. Its actual-current
denominator is never replaced. The factor3 follows exactly from
\(N-3=3(t-1)\), followed by concavity for lower moment orders.

For thresholds\(0<E_-<E_+\), the derivative tails obey

\[
\frac{[G_+]_{0<E\le E_-}}{c_2}
\le\sinh E_-\tanh(tE_-/2),
\]

\[
\begin{aligned}
\frac{[G_+]_{E\ge E_+}}{c_2}
\le\min\Big\{&\frac14e^{(N-4)N^3(2240+64\log\beta_N)-(t-3)E_+},\\
&\frac12e^{(N-3)N^3(2240+64\log\beta_N)-(t-2)E_+}\Big\}.
\end{aligned}
\]

These intervals account for the entire unchanged spectrum. They do
not alter the character cutoff or regulator. The available high-gap
threshold is extensive and supplies no positive shifted-square value
on the intervening band.

## 3. Both magnetic orientations and the improved negative margin

Keeping both\(r^N\) and\(s^N\) in the same complete source row budget gives

\[
[-\partial_0^c\langle\chi^B,\chi^B\rangle_t]_{\mathrm{band}}
\le\frac{12}{1+m}\sup_{E\in\mathrm{band}}
\frac{2\sinh E\sinh(tE/2)}{\cosh(3tE/2)}.
\]

The full coefficient has a unique maximum. At\(t=12\), exact rational
root isolation gives

\[
\frac{42973550118824234273955}{10^{24}}
<\sup_{E>0}\frac{2\sinh E\sinh(6E)}{\cosh(18E)}
<\frac{42973550118824234273956}{10^{24}}.
\]

Monotonicity of\(\sinh z/z\) gives the all-\(t\) consequence

\[
\sup_{E>0}\frac{2\sinh E\sinh(tE/2)}{\cosh(3tE/2)}
<\frac{13}{25t},\qquad t\ge12.
\]

Therefore the actual integrated forms obey

\[
\boxed{\begin{aligned}
0<-\partial_0^c\langle\chi^B,\chi^B\rangle_t
&<\frac{156}{25(1+m)t},\\
A+C&>-\frac{39}{25(1+m)t},\\
\frac{A+C}{c_2}&>-\frac{303264}{64775Nc_2}.
\end{aligned}}
\]

The bound remains negative. The certified lower value for the complete
shifted square on a prescribed middle band is still zero. The strict
total Gram does not locate its positive weight inside that band.

## 4. Full density differentiation and both propagated kernels

[Complete ordered formulas](commutator/full_density_propagated_commutators.md).
Combining the determinant and exterior derivative before estimating
retains the exact ordered-hole scalar contact. Including both pairing
derivatives gives

\[
\boxed{\begin{aligned}
\|(F_m^{\mathrm{can}})^{-1}D_i^jF_m^{\mathrm{can}}\|
&\le\frac{90}{(1+m)^2}+\frac{18\sqrt{10}}{1+m}+9\\
&<\frac{5259577581}{33566405}<157.
\end{aligned}}
\]

Equations(13)–(15) of that proof give the full electric and magnetic
commutator kernels, both full source/density derivatives, the two
divided-source orders and both exterior transfer factors. Summing the
complete spatial source before estimating yields electric column bound

\[
9N^3\left(12+\frac{314}{\beta_N}\right)\sqrt{23}<1494N^3
\]

and magnetic column bound\(34N^{3/2}\). All original coefficients and
cubic terms remain. These are bounds on the complete kernel coefficients;
intervening transfer factors still have their original noncommuting order.

The inherited symmetrized contact disappears only after the full
thermal centered difference. Both surviving ordered commutators in
its sewn trace remain. The coefficient estimates do not compare
that mixed trace against the actual electric derivative square.
No pointwise density inverse is used as a transfer inverse.

## 5. The independent signed endpoint question

[Complete two-history expansion and signed search](signed/complete_two_transition_signed_search.md).
The numerator remains

\[
\frac{2P}{Z_N^2}
=mW+(\partial_0^cc_1)b_1-(\partial_0^cc_2)b_2,
\qquad
\frac\delta W=\frac{A+C}{G_+}\quad\text{on }P=0.
\]

The full numerator expansion has two independent transition sums.
Its ordinary factor uses\(\sinh E\sinh(tE/2)\); its\(\gamma_0\)
factor uses\(\sinh E\cosh(tE/2)\). Substituting
\(\chi^E=2(\chi^E+\chi^B/2)-\chi\) cancels the complete current
contribution only after exchanging the two independent sums, and
changes the coefficient4 to8. It supplies no endpoint sign.

At the admissible cap endpoints, one possible original bracket would
require the separately evaluated inequalities

\[
\begin{aligned}
[(\partial_0^cc_1)b_1-(\partial_0^cc_2)b_2]_{m=-1/2592}
&<W(-1/2592)/2592,\\
[(\partial_0^cc_1)b_1-(\partial_0^cc_2)b_2]_{m=1/2592}
&>-W(1/2592)/2592.
\end{aligned}
\]

Neither is established. These endpoints are optional examples under
the original criterion. The inherited scalar contact cancels the
bare W term in the mass derivative, so no monotonicity follows.
No regular sequence satisfying the original\(N|P/\widehat\delta|\to0\),
or admissible original vanishing-order alternative, is obtained.
The original Pfaffian polynomials, including singular charts, remain.

## 6. Evidence, scope and attribution

There are **two primary exact method groups** and **zero new diagnostic
groups**. The signed search is an expansion/scope record, not another
claimed result. Five read-only programs are replayed: two author
verifiers and three separately implemented calculation checkers.
Their finite algebra checks do not evaluate the interacting integrals.
The all-N statements are the analytic arguments in the two proofs.

| Component | Author | Distinct analytic scope review |
|---|---|---|
| Complete two-gap bounds | /root/current_margin_audit | [staple review](reviews/staple_bands_review.md) |
| Complete propagated kernels | /root/staple_tensor_extension, with disclosed coordinator contributions | [current-margin review](reviews/current_margin_commutator_scope.md) |
| Signed-search record | /root/signed_acceptance | [current-margin review](reviews/current_margin_signed_review.md) |

The [coordinator's calculation review](reviews/root_commutator_review.md)
discloses its contributions and is not represented as an author-independent
analytic review. All reviews are internal AI reviews, not external human
refereeing or formal proof-system verification. The [acceptance review](acceptance/acceptance_review.md)
checks the unchanged original criteria; it adds no credit.

[input_provenance.json](input_provenance.json) binds fifteen complete
source copies and seven inherited references, covering seventeen original
paths and sixteen unique Git blobs. The three canonical protected files
remain byte-identical. The [verification manifest](verification_manifest.json)
binds every packet file and the dedicated workflow. The complete input
tree has4420 leaves and710 directories including its root. Publication
preserves every inherited non-discussion leaf and the470608-byte original
discussion prefix. Direct Ward PR227 remains a separate unchanged history.

From the repository root, with Python3.12, SymPy1.14.0 and mpmath1.3.0:

```sh
python -I -B n1/research/cliff40_20261126/15/b08_bv_two_gap_20261129/verify_packet.py --replay
```

The next missing estimate is a positive complete shifted-square lower
value on a certified physical transition band strong enough to exceed
the magnetic quarter, or a signed bound for both propagated commutators
relative to the actual electric norm. Signed longitudinal endpoint
values and determinant exclusion still need independent control, unless
the original admissible small-ratio construction is established directly.
