# Complete marked electric amplitudes at the actual current signal

29 November 2026, America/New_York. Human operator: Li Botao.
Coordinator: ChatGPT, GPT-6 Astra Pro, `/root`; component authors
and distinct internal AI reviewers are attributed below.
Issue #149, task `cliff40-15`, original Wilson–Majorana B08.3.
Explicit continuation of PR #232 at
`836b6f54e8a21c5478d0f681924a3e88bb29420b`, tree
`ed039a5f4a882427ef795901318e3c2a57ae36ca`.

**Result:** all selected center signs can be integrated inside the
complete electric amplitudes after two-slice pairing, with a strict
further reduction of the first error diagonal. Two local kinetic
estimates now use the actual complete-current divisor and tend to
zero on the original family. An explicit original-source calculation
also shows why a uniform conditional current comparison fails even
after these exact finite sums. The remaining Haar integral, actual
numerator endpoint signs and the physical determinant margin are
not certified. Reviewed score remains **1011/25 = 40.44**;
new completion credit is zero.

## 1. Unchanged original problem

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad |m|\le1/2592,
\qquad\beta_N=4\log N,\qquad J=\lceil64\log N\rceil-2.
\]

All original gauge links, Majorana fields, source coefficients,
spinor contractions, clover leaves, even and odd sign patterns,
singular-chart Pfaffian polynomials and contacts remain. Both
electric boundary characters, both thermal arcs and independent
physical histories remain. The actual \(c_2\), not a conditional
or character current, fixes the physical normalization.

The [inherited strict Wronskian reduction](../b08_bv_joint_remainder_20261129/signed/electric_response_zero_exclusion.md)
still gives, at each same physical mass,

\[
P=\widehat\delta=0
\quad\Longleftrightarrow\quad
\widehat\tau_1=\widehat\tau_2=0.
\]

The original acceptance route is an actual signed numerator bracket
with determinant exclusion on the possible-zero set, or an original
admissible sequence with
\(N|P/\widehat\delta|\longrightarrow0\).
No uniqueness, slope, exact-root sequence, or full period-36 quadrature
is added as a requirement. The independent direct Ward lane and its
mass-domain theorem are not modified or imported as a new BV criterion.

## 2. Complete marked signs and the surviving Wilson factor

The [complete amplitude calculation](contraction/complete_marked_source_amplitudes.md)
uses the same disjoint selected temporal links as PR #232. Every
grouped coefficient \(\widehat\tau_{i;ef}\) is the complete
original signed spinor/Pfaffian coefficient. Each selected sign is
summed with that source inside the amplitude, before its square.

After two-slice pairing, exactly \(4N^3\) flipped temporal
plaquettes remain outside the selected stars. The exact result has
two source sums: groups with no selected sink edge multiply
\(\sinh(\beta_N\sum x_p)\) over these plaquettes; groups with
a selected sink edge multiply the corresponding \(\cosh\) and
that star's full odd mean. All full and finite even/odd star factors,
both complete finite products and all source coefficients remain in
equations (6)–(8) of the calculation.

Let the inherited average subscripts specify the exact finite sums
already defined there. The new error upper matrix is

\[
\left[\int dU\,
\langle\widehat\tau_i(w-w_J)\rangle_{\varepsilon,\mathrm{pair}}
\langle\widehat\tau_j(w-w_J)\rangle_{\varepsilon,\mathrm{pair}}
\right]_{i,j=1,2}.
\]

Its difference from the preceding `vac,pair` matrix is the complete
marked conditional covariance, positive semidefinite with the
weighted mixed terms retained. For the actual first response,

\[
\int dU\,
\langle\widehat\tau_1(w-w_J)\rangle_{\mathrm{vac},\mathrm{pair}}^2
>
\int dU\,
\langle\widehat\tau_1(w-w_J)\rangle_{\varepsilon,\mathrm{pair}}^2
\]

at every admitted period and mass. The proof uses the nonzero
original source polynomial, its complete center parity and the
linear independence of the full Wilson exponentials from the entire
finite character polynomial. It provides no numerical current-relative
size. A nonzero source polynomial is not a nonzero signed physical
integral.

At period 36 the exact geometry has 559872 selected links, 62208
selected sink edges, two selected probe edges and 497662 other
selected signs. The complete source parity rectangle has 186627
groups. The calculation retains the full matrix covariance among
them; it does not enumerate assigned artificial source values.

## 3. Two bounds with the actual complete-current divisor

Both results use the original kinetic-centered full-current column

\[
T^{(t-4)/2}(TT_{\chi_a}T)T^{(N-t-4)/2},
\qquad
\sum_a\|T^{(t-4)/2}(TT_{\chi_a}T)T^{(N-t-4)/2}\|_2^2
=N^3Z_Nc_2(t)>0.
\]

The common polar unitary transforms the transfer and entire source
together. All following bounds apply at this specified cut.

The [one-link remainder theorem](normalization/complete_current_character_remainder.md)
proves the strict gap
\(I_l(\beta)/I_1(\beta)<e^{-31\beta}\) for
\(l\ge\lceil16\beta\rceil-1\), \(\beta\ge4\).
Its actual-current-normalized squared relative half-kinetic error
is bounded by

\[
\min\!\left\{1,
\frac{2^{45}}{93\beta_N}[1+\log(1+\beta_N)]\right\},
\qquad
\frac{2^{43}}{93}
\frac{1+\log(1+4\log N)}{\log N}\longrightarrow0.
\]

The identical argument for the whole spatial product instead gives
\(\min\{1,2^{45}N^3[1+\log(1+\beta_N)]/(31\beta_N)\}=1\)
on the original family. This is the limitation of the available
upper bound, not a lower bound for the actual full error.

The [two-boundary theorem](boundary/actual_current_two_boundary_bound.md)
keeps the complete finite-kernel residual

\[
Xk_J-\beta_N(Xx)k_J
=-e^{-\beta_N}(Xx)\left[
I_{J+1}\frac d{dx}\operatorname{tr}_{(J+1)/2}
+I_{J+2}\frac d{dx}\operatorname{tr}_{J/2}\right].
\]

After division by \(\beta_N\) and full kinetic half-conjugation,
its exact coefficients of the original derivative on labels
\(J+1,J\) are

\[
-\frac{I_{J+1}}{2(J+2)I_{J+2}},
\qquad
-\frac{I_{J+2}}{2(J+1)I_{J+1}}.
\]

The complete three-color squared coefficient is bounded by
\(289/4\); the inherited logarithmic kinetic gap is larger than
\(7\beta_N\). With every other finite kinetic factor retained,
the relative squared norm for either original two-link endpoint
derivative obeys

\[
\frac{289\,2^{45}}{21\beta_N}[1+\log(1+\beta_N)]
=\frac{289\,2^{43}}{21}
\frac{1+\log(1+4\log N)}{\log N}\longrightarrow0.
\]

The endpoint factor four retains its mixed term by the squared
triangle inequality. These bounds are uniform on the original mass
window. They do not commute a boundary through the complete fermion
density/source, control the coherent sum of all endpoint insertions,
or identify a local kernel error with the physical marked remainder.

## 4. An actual conditional failure, with the full Pfaffian retained

The [original pulse calculation](separator/complete_pulse_current_comparison.md)
evaluates the complete model at temporal identity links and spatial
direction-one links

\[
U_{(1,\vec x),1}=U_{(t+2,\vec x),1}
=\operatorname{diag}\!\left(
\frac{16N+i}{16N-i},\frac{16N-i}{16N+i}\right),
\]

with every other link equal to identity. It does not restrict the
integration domain or replace a source. The original current sink
vanishes on its entire selected sign orbit and after pairing.
The full charged Pfaffian remains positive, proved through the
complete Wilson singular-value bound along the link path.

Both electric readouts are evaluated with the complete spinor
traces and both antiperiodic thermal images. The physical Wilson
ratio under the two-slice change remains exactly

\[
\exp\!\left[-\frac{2\beta_NN^3}{3}
\left(11+\frac{256N^2-1}{256N^2+1}\right)\right].
\]

The original signed tail at this pulse is larger than
\(23q_{N,J}/32\). Comparing both even and odd star means separately
then proves, for all admitted masses and periods,

\[
\langle w\widehat c_2\rangle_{\varepsilon,\mathrm{pair}}=0,
\qquad
\langle w\widehat\tau_1\rangle_{\varepsilon,\mathrm{pair}}<0,
\qquad
\langle(w-w_J)\widehat\tau_1\rangle_{\varepsilon,\mathrm{pair}}<0.
\]

Equation (38) of the calculation gives a strict explicit positive
factor times \(-q_{N,J}/32\) for the last quantity. Continuity
extends violation of any finite uniform conditional current bound
to a nonempty open set, so it is not an argument based on a
measure-zero exceptional field. The actual integrated current still
satisfies \(Z_Nc_2>0\). Control after the remaining Haar integral
is still possible and still required.

## 5. Review, exact replay and remaining acceptance

| Component | Author | Distinct reviewer |
|---|---|---|
| Complete marked amplitudes and covariance | `/root/staple_tensor_extension` | `/root/signed_acceptance` |
| Actual-current one-link remainder | `/root/signed_acceptance` | `/root` |
| Both electric boundary kernels | `/root` | `/root/staple_tensor_extension` |
| Original pulse and conditional comparison | `/root/current_margin_audit` | `/root/staple_tensor_extension` |

All authors and reviewers are instances of ChatGPT, GPT-6 Astra Pro.
These are distinct internal AI reviews, not external human refereeing.
The original pins, source copies and protected files are recorded in
[input_provenance.json](input_provenance.json). Frozen receipts and
reviews bind the complete scientific bytes. The gate runs read-only:

```sh
python -I -B n1/research/cliff40_20261126/15/b08_bv_marked_signal_20261129/verify_packet.py --replay
```

There are six primary exact method groups: two marked-amplitude groups,
one local remainder group, one two-boundary group and two pulse groups.
Source checks, reviewer replays and publication preservation audits
are not counted as additional scientific method groups. Finite
geometry and algebra checks do not constitute the remaining
interacting Haar integral. The analytic all-period statements have
their complete proofs and separately attributed scope reviews.

The unchanged remaining task is a joint signed electric-origin
exclusion on the possible-zero set together with actual same-mass
numerator endpoint signs, or the original admissible small-ratio
sequence. The complete source-weighted remainder and the physical
two-history divisor \((Z_Nc_2)^4\) must still be compared after
the remaining adjoint Haar integration. No unweighted cancellation,
aligned-vacuum deficit, conditional current, raised cutoff, or local
constituent bound is used to assert that missing result.

The ledger, the canonical assessment, every inherited source and
direct Ward PR #227 at `9696f48a5e17299b1bb838ff9c895072f864f1db`
remain unchanged. This packet records scientific progress with no
new completion credit toward 40.45.
