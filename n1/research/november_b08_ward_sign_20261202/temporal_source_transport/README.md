# Complete temporal source transport in the original current normalization

2 December 2026. Task `cliff40-16`, Issue [150][issue], Wilson–Majorana
B08.3, continuation of [PR 292][pr]. Human operator: Li Botao.
Authors and separately attributed internal reviewers: OpenAI ChatGPT,
GPT-6 Astra Pro. Scientific input:
`7afea40e945d02113c0045ad58025cbc67d4ed1d`. Integration also retains the
concurrent current-Gram and Ward-reader work at
`e29f4c008f45ef84958ac43ecf7689e26127646a`.

The complete original Ward defect preserves any established bound relative
to the original propagated current under inward temporal transport, with
constant one. Every differentiated density term, point-split cubic term,
coherent contact and cross term remains inside that complete source. The
initial small bound, its placement at the original clock, and the signed
reader conditions needed for the negative endpoint remain unproved.

## Exact whole-source result

Use the original positive canonical transfer `T`, signed partition `Z_N`,
complete current `chi`, and original positive reading `c_2(t)`. The
prescribed parameters are

\[
m=-\frac12,\qquad\beta=4\log N,\qquad
3\mid N,\quad N\ge36,\qquad t=N/3.
\]

The [complete current calculation](complete_current_forward_transport.md)
verifies the original coherent adjunction, with its full Haar
anticommutator, and proves

\[
\sum_a\left\|
T^{(t-2)/2+k}T_{\chi_a}T^{(N-t-2)/2-k}
\right\|_2^2
\le N^3Z_Nc_2(t),\qquad0\le k\le N/6.
\tag{1}
\]

The output index `a` runs over all four original spinor positions. The
norm is the Hilbert–Schmidt norm on the complete physical Hilbert space.
Every displayed transfer power is nonnegative. The right side retains
the original separation and its actual interacting long-distance signal.

The [complete Ward calculation](complete_ward_temporal_transport.md)
checks directly that the published four-step strip identity applies for
every real `m>-1`, including this endpoint. In the original source order,

\[
\begin{aligned}
T_{B_0}^{(4)}
&=-\frac12\left(T^2T_{S_0}^{(2)}-T_{S_0}^{(2)}T^2\right)
  +\frac12TT_\chi^{(2)}T,\\
S_0&=\gamma_0(\chi^B-\chi^E),\\
\left(T_{B_{0,a}}^{(4)}\right)^\dagger
&=\sum_b(-C\gamma_0)_{ab}T_{B_{0,b}}^{(4)}.
\end{aligned}
\tag{2}
\]

Here `B_0` is the original complete mass-independent Ward defect; the
action-variation defect is `B_0+m chi`. The superscript `(4)` records
the four-step marked strip. The strip identity is inherited and is not
claimed again as new. Its full source, mass domain and normalization are
checked before using its new transport consequence:

\[
\frac{\displaystyle\sum_a\left\|
T^{(t-4)/2+k}T_{B_{0,a}}^{(4)}T^{(N-t-4)/2-k}
\right\|_2^2}{N^3Z_Nc_2(t)}
\le
\frac{\displaystyle\sum_a\left\|
T^{(t-4)/2}T_{B_{0,a}}^{(4)}T^{(N-t-4)/2}
\right\|_2^2}{N^3Z_Nc_2(t)},
\quad0\le k\le N/6.
\tag{3}
\]

The same inequality holds for the whole `B_0+m chi`. It prices the
complete sum, including its interference terms. It does not assign the
same bound to each isolated differentiated or cubic constituent.

## Complete temporal derivative and its exact clock

The [padding calculation](complete_temporal_source_padding.md) keeps
the exact four-step derivative

\[
T_{\partial_0^c\chi}^{(4)}
=\frac12\left(T^2T_\chi^{(2)}-T_\chi^{(2)}T^2\right).
\tag{4}
\]

Its complete square, including the mixed term, is the original centered
second difference

\[
\sum_a\left\|
T^{(s-4)/2}T_{\partial_0^c\chi_a}^{(4)}
T^{(N-s-4)/2}\right\|_2^2
=\frac{N^3Z_N}{4}
\left[c_2(s-2)+c_2(s+2)-2c_2(s)\right].
\tag{5}
\]

For `1<k<=N/12`, the full paired transfer spectral sum gives

\[
\frac{\displaystyle\sum_a\left\|
T^{(t+2k-4)/2}T_{\partial_0^c\chi_a}^{(4)}
T^{(N-t-2k-4)/2}\right\|_2^2}{N^3Z_Nc_2(t)}
\le
\frac{2}{k^2-1}\left(\frac{k-1}{k+1}\right)^k.
\tag{6}
\]

Choosing `k=floor(N/12)>=3` covers every required period and gives

\[
\frac{2}{k^2-1}\left(\frac{k-1}{k+1}\right)^k
\le\frac{2}{3^2-1}\left(\frac{3-1}{3+1}\right)^3
=\frac1{32}.
\tag{7}
\]

This controls the derivative at separation `t+2 floor(N/12)` relative
to the current at separation `t`. It is not a derivative estimate at
the original Ward clock. The complete action defect satisfies the same
derivative estimate with the original `chi^B-chi^E` norm on the right;
the required comparison of that norm with the `chi^B+chi^E` norm remains
explicit in the Ward note.

## Mixed halos, complex coefficients and the original readers

The [mixed-form calculation](complex_and_mixed_temporal_bounds.md)
uses the same potential-centered current forms as the published spatial
halo theorem. Both shifted arcs remain at least their original minimum,
so the original per-plaquette constant holds throughout the inward
interval. Positive-form Cauchy–Schwarz then bounds mixed halo insertions
between any two inward columns in the original unshifted current norm.
Every coherent cross term is retained.

For complex coefficients, coherent adjunction conjugates the coefficients.
For the complete four-reader source it also reverses the coefficients
of `gamma_0 chi^E` and `gamma_0 chi^B`. The calculation retains this
involution and the resulting reflected partner rather than assuming
single-source contraction for an arbitrary reader combination.

In particular, the concurrent [original Ward sign criterion][criterion]
uses the frozen reader weight
`G_+ I+(partial_0^c c_1) gamma_0`, with `G_+=-partial_0^c c_2` and
`G_+>|partial_0^c c_1|`. Reflection changes that weight to
`G_+ I-(partial_0^c c_1) gamma_0`. The exact inward bound includes
both original weighted norms with coefficients `1-6k/N` and `6k/N`.
Constant-one contraction of the unweighted norm does not by itself
establish the single weighted comparison used by that sign criterion.

The placement restriction is also exact. The two columns of a multiplier
recentered within an original fixed-separation trace have opposite shifts.
Both are inward only at zero shift. A collar with shifts `k+u` and `k-u`
is controlled when `|u|<=k` and `k+|u|<=N/6`; its actual source separation
is `t+2k`. Reaching either original source boundary lies outside this
inward interval.

## Source contracts and scientific acceptance

The November QCD declarations [Regulator.raw, Z and average][qcd-core]
retain the actual unmarked divisor. [SourceRead.TaperHol.test and
Calibration.Transported][qcd-calibration] require the complete marked
density to be carried on the same run. The chiral [grade_phase and
multiplied][chiral-cone] declarations retain the odd reflection phase
and their full support hypotheses. These source contracts are read at
their immutable November pins and recorded in
[november_source_contracts.json](november_source_contracts.json).
The native Majorana coherent theorem supplies the actual adjunction
used here. No Dirac-to-Majorana or continuum theorem is inferred from
those source definitions.

The [existing B08.3.3 acceptance][acceptance] still requires

\[
P_N\!\left(-\frac12,4\log N\right)<0
\qquad\text{for every }3\mid N,\ N\ge36.
\]

The initial complete-residual bound, the original clock placement and
the required reader orientation have not been proved. The already
credited current supplier receives no second award. The reviewed score
remains `1012/25 = 40.48`; no acceptance criterion or scoring file changes.

## Verification and separate review

Run from this directory:

```sh
python -I -B verify_full_current_adjunction.py
python -I -B verify_complete_temporal_source_padding.py
python -I -B verify_complex_and_mixed_temporal_bounds.py
```

The first checker retains all 64 states of six canonical modes and all
four original outputs. It checks all 220 cubic coherent coefficients
and all 220 complete density derivatives. The padding checker verifies
the original commutator orientation, full native and Ward sources,
both arcs, the exact derivative square and its stated inward bound.
The mixed checker covers coefficient conjugation, reflected reader
weights, complete mixed traces, halo constants and placement. Their
finite matrices check the declared algebra; the analytic proofs supply
the all-period statements. No interacting gauge quadrature or Lean
verification is claimed.

The two transport checkers also accept `--source-cache` for the immutable
files in their accompanying manifests. Source caches are inputs to that
audit. Execution receipts, separate internal AI reviews and the
publication validation record state which commands and byte checks ran.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/150
[pr]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/292
[criterion]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e29f4c008f45ef84958ac43ecf7689e26127646a/n1/research/november_b08_ward_sign_20261202/gram_changed_source_20261202/residual_gram_ward_orientation.md
[acceptance]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/6628e24b45b30b59b79c3093d7aa6bb2efc15138/n1/milestones/catalog.md#b0833
[qcd-core]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Finite/Core.lean
[qcd-calibration]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean
[chiral-cone]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Reflect/Cone.lean
