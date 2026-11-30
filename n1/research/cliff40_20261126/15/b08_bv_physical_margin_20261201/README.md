# Physical magnetic control and the complete Wilson remainder

1 December 2026, Asia/Shanghai. Human operator: Li Botao.
Actual system: ChatGPT, GPT-6 Astra Pro.
Issue 149 / `cliff40-15`, Wilson–Majorana B08.3, continuing PR #239.
Input commit: `baf072ab38acceeb214ef348394e2009379d7f3e`.
The work and review assignments are in [WORK_PACKET.md](WORK_PACKET.md).

## Actual thermal improvement

For every original cutoff and every mass in the full signed cap,

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le1/2592,\qquad \beta_N=4\log N,
\]

the complete physical spatial-slice expectation obeys

\[
\frac1{N^3}\left\langle\sum_{p\ {\rm spatial}}
 \left(1-\frac{\operatorname{tr}U_p}{2}\right)\right\rangle_m
<\frac{48}{\beta_N}.
\]

The full magnetic source, both coherent orders and both thermal arcs
then give

\[
\boxed{
0<-\partial_0^c\langle\chi^B,\chi^B\rangle_t
<\frac{\min\{156,4992/\beta_N\}}{25(1+m)t}
\le\frac{1213056}{64775N}\min\left\{1,\frac8{\log N}\right\}.
}
\]

The new term is strictly better at every admitted \(N\ge2982\).
The calculation uses the original positive spatial-slice marginal,
including negative bare masses. It keeps the temporal convolution
factors and all temporal holonomies in the partition comparison.
The earlier PR #207 thermal bound and the inherited full magnetic
identity are credited at their exact input revisions.

[Complete proof](conditional/complete_spatial_thermal_magnetic_bound.md)
· [Exact check](conditional/verify_spatial_thermal_magnetic_bound.py)
· [Receipt](conditional/spatial_thermal_magnetic_receipt.json)

## Full spinor energy and original Ward contacts

The exact Wilson exponential-weight identity retains its positive
spatial differences, temporal face energy and full spinor remainder.
Both temporal orientations are proved, and the actual circular seam
correction is kept. The complete curvature-row commutator contains
both transported-curvature differences and Clifford commutators.

An explicit field in the original even-period family makes every
four-leaf clover vanish while its full Ward insertion still has a
nonzero Grassmann-degree-one term. The complete cubic insertion is
also retained. This rules out a fieldwise cancellation of the full
Ward remainder into expressions quadratic in those clovers. It does
not determine a signed integrated numerator.

[Full spinor identities](signed/complete_tilted_coercivity_and_clover_contacts.md)
· [Complete Ward contact calculation](signed/complete_ward_clover_cancellation_test.md)
· [Noncommuting-link check](signed/verify_complete_tilted_coercivity.py)
· [Original Ward check](signed/verify_complete_ward_clover_cancellation.py)

## The determinant implication at the actual endpoint

The new magnetic budget strengthens the preceding same-mass
determinant enclosure. At the fixed endpoint \(m=1/2592\), the actual
PR #207 current-frequency theorem also proves that the sufficient
determinant test using this polynomial absolute budget fails for all
sufficiently large cutoffs. This conclusion concerns that sufficient
test; it gives neither the sign of the actual determinant nor an
obstruction to a mass-dependent residual construction.

[Exact implication and cutoff constants](residual/actual_endpoint_margin_scope.md)
· [Exact check](residual/verify_actual_margin_scope.py)
· [Receipt](residual/actual_margin_scope_receipt.json)

## Verification and acceptance

Run the read-only packet gate from a complete checkout. The separate
input checkout must be the exact PR #207 commit declared in
`input_provenance.json`:

```sh
python -I -B n1/research/cliff40_20261126/15/b08_bv_physical_margin_20261201/verify_packet.py --external-input-root /path/to/pr207-inputs
```

The gate checks every frozen packet file and imported source, executes
the exact finite programs and compares their output with the committed
receipts. The dedicated workflow reads the two immutable input
revisions. Its hosted result identifies the actual output commit.
Distinct internal AI reviews are stored in `reviews/`; they are not
external human refereeing or formal verification of the analytic proofs.

The unchanged accepted target still needs actual admitted masses with

\[
\widehat\delta_N(m_N)\ne0,\qquad
N\left|P_N(m_N)/\widehat\delta_N(m_N)\right|\longrightarrow0,
\]

or the complete actual endpoint supplier. Neither has been proved
here. The reviewed value remains \(1011/25=40.44\).
