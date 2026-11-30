# Acceptance review: physical magnetic budget and complete Ward contacts

1 December 2026, Asia/Shanghai. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/acceptance_audit`.
This is a distinct internal AI review, not external human refereeing
or a formal proof-system certificate.

**Accept the four calculations at their stated bounded scope.
New completion credit: zero. Reviewed score: `1011/25 = 40.44`.**
No ledger, weight, acceptance clause, source or physical family changes.

## Input and independence

The input is PR #239 commit
`baf072ab38acceeb214ef348394e2009379d7f3e`, tree
`af353613157458fba38c6a28c839c8b3ed945cf1`.
The separately inspected PR #207 input is
`2d8fdb9cc98ee492e7ab9406fa3dd841edc316a6`.
This review covers this packet only, not the whole of PR #207 or
the separate direct Ward workstream.

I did not author the proof manuscripts or verifier programs.
I independently checked the thermal argument against the original
mass-normalization and positive-tilt sources, checked the folded
spinor orientation, and verified the Ward witness's force sign.
I had suggested the necessary condition that `G_+` exceed the
substituted absolute magnetic budget and its fixed-endpoint failure.
I therefore disclose that contribution rather than claim complete
independence from the residual argument's idea. Its distinct
analytic review is [residual_review.md](residual_review.md), by
`/root/history_exchange`, SHA-256
`27eeaa6e5d7fda71ba80657f68e87a106d7c4314a0c753f15374778521f3d7c4`.
I also checked the residual's final constants and replay.

The original family remains

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad |m|\le1/2592,
\quad g_N^2=1/\log N,\quad\beta_N=4\log N.
\]

Every original spinor output, clover leaf, canonical-density term,
oriented Pfaffian coefficient, Wilson/source/cubic contact,
thermal arc and independent history remains. The current norm is
still exactly

\[
N^3Z_Nc_2(t)=
\sum_a\left\|T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}\right\|_2^2.
\]

## Mathematical decisions

### Original spatial thermal bound

The positive original temporal trace supplies a positive
single-spatial-slice marginal even at negative mass. The proof
does not infer positivity of the joint spacetime gauge law or
change the spatial spin seams. The noncommuting Schatten inequality
is valid; its scalar multiplier commutes with the local density,
not with the transfer.

Temporal gauge fixing retains all `N^3` temporal holonomies and
gives exactly the convolution exponent `3N^3(N-1)`. The denominator
tree leaves exactly `3N^4+1` independent links. The full signed-cap
partition lower bound requires no inverse background Pfaffian.
The full SU(2) half-angle integral, cancellation of the leading
logarithmic powers and finite-size estimates give the exact cost

\[
\frac{959}{20}-\frac{35}{72}+\frac38+
\frac{299}{20\cdot36^4}
=\frac{1607019563}{33592320}<48.
\]

The four-leaf square and full magnetic anticommutation identity
have the stated color normalization and retain all spatial cross
terms of `B_m^{-1}`. Both thermal orientations give the factor
`(16/2)(13/25)=104/25`. Thus the actual complete bound is

\[
0<-\partial_0^c\langle\chi^B,\chi^B\rangle_t
<
\frac{\min\{156,4992/\beta_N\}}{25(1+m)t}
\le\frac{1213056}{64775N}
       \min\left\{1,\frac8{\log N}\right\}.
\]

The manuscript correctly credits PR #207's earlier full magnetic
identity and inverse-coupling budget. The new thermal cost is
smaller than its prior cost greater than `150`; inverse-coupling
decay itself is not claimed as new. This unmarked slice bound is
not a lower bound for the separated current or a relative magnetic
comparison. The electric-row enclosure retains the actual `c_2`.

### Complete tilted Wilson energy

Both full-spinor tilt identities, their nonzero Dirichlet face
energy and their explicit completing-square inverse bound check.
The original circular seam has the additional coefficients in
equation (10); it cannot be treated as a Dirichlet face. Both arcs
and all face couplings must remain in a reconstruction.

The rectangular composite-source identity retains both transported
curvature differences and Clifford commutators. It is a product
rule, not a replacement fermion action. In the original folded
transfer orientation the candidate residual is
`chi^E-chi^B-gamma_0 chi`, with the opposite tilt's
`I+gamma_0` penalty. The reversed orientation has the opposite
sign. No temporal eigenspinor condition is imposed on generic
original transitions.

The complete electric marked operator still contains the
anticommutator with the full canonical density, both half-clovers,
density derivatives, cubic contacts and coherent orders. The
existing spatial magnetic current-cut estimate does not control
every temporal electric contact. The absolute inverse bound and
the frequency limit do not establish a small residual in the
original separated-current norm.

### Full Ward cancellation test

On the stated alternating links at every even admitted period,
the four temporal leaves cancel in inverse pairs; all other
clover leaves are identities. Differentiating the entire original
Wilson action gives two temporal contributions of
`2(-1)^x0 sin(g_N^2/N^4)` and four zero spatial contributions.
The endpoint average and inverse adjoint transport give the
claimed negative force, hence the positive degree-one coefficient
`4(-1)^x0 sin(g_N^2/N^4) gamma_1 lambda^3` in `B_0`.

All original point-split cubic coefficients remain with factor
`g_N^2/4`. A degree-three Grassmann polynomial cannot cancel that
nonzero degree-one coefficient before integration. The exact
small-action bounds

\[
S_W/g_N^2\le2/(N^4\log N),\qquad
\|U_p-I_2\|\le1/(N^4\log N)
\]

show that the pointwise obstruction also occurs at arbitrarily
small plaquette size. This excludes the asserted universal clover
factorization. It assigns no measure or weight to that field
family and excludes no integrated Ward cancellation or physical
numerator sign. The two temporal seam endpoints are retained.

### Actual endpoint limitation

The exact improvement condition is `log N>8`. The exponential
series certifies `2980<exp(8)<2981`, so the first admitted improved
cutoff is `2982`. The whole-cap and positive-endpoint coefficients
are `9704448/64775` and `9704448/64825`.

The complete determinant identity retains its mixed term and
implies that `W^2` is at most `G_+` times the strictly positive
bracket in equation (5). The pinned actual frequency theorem,
with both full temporal contributions retained, gives

\[
\lim\frac{\log G_+}{N}
=-\frac13\log\frac{2593}{2592}<0,\qquad
\lim\frac{G_+}{c_2}=\frac{5185}{13442112}.
\]

The substituted magnetic upper budget has logarithm divided by
`N` tending to zero. Therefore the stated sufficient determinant
test fails eventually at the fixed positive endpoint. This is not
a sign or zero of the actual determinant or numerator, and does
not rule out the actual magnetic norm or other selected masses.
The distinct residual review independently checks this implication.

## Acceptance remains open

I read `B08.3.3`, `B08.3.4` and `B08.3.5` and their
`route_acceptance.wilson_majorana` clauses. The first two require
actual strict numerator signs on one common declared family,
fixed coupling and paired intervals, covering every required
cutoff. The new packet supplies neither sign. Ordered reference
signs and fixed-period weak-coupling neighborhoods do not suffice.

The residual route remains eligible without endpoint signs,
uniqueness, a positive determinant, a nonzero slope, an exact root
at each cutoff or any prescribed stronger convergence rate.
It requires actual admitted masses, with the original limiting
quantifiers and necessary selection data, satisfying

\[
\widehat\delta_N(m_N)\ne0,\qquad
N|P_N(m_N)/\widehat\delta_N(m_N)|\longrightarrow0.
\]

No such masses are constructed here. The normalized determinant
and physical absolute anchor required by `B08.2.2` are also not
supplied. No new spin-alignment condition is imposed as an
additional acceptance requirement by this review.

## Final byte bindings and actual replays

Paths below are relative to this packet. These hashes were
computed from the final proof and verifier bytes.

| File | Bytes | SHA-256 |
|---|---:|---|
| `conditional/complete_spatial_thermal_magnetic_bound.md` | 21318 | `cd51261c77f14599cd7610e0016cb4d1452f69ed3b8e20e99f77580723b4e0e2` |
| `conditional/verify_spatial_thermal_magnetic_bound.py` | 8950 | `6ad8e1cc091bcbd3cad00783879d49d5726729a993128648590448614bd04ee6` |
| `signed/complete_tilted_coercivity_and_clover_contacts.md` | 15553 | `d5e9621aaa6ec4c3d7976bac934b33ac54d199c965131e0a0a33426748892593` |
| `signed/verify_complete_tilted_coercivity.py` | 15057 | `fc5f3c5e34d63348fab187cbc5f7a12fc57db3a3d9fd9561a5f7f4621a9b93a2` |
| `signed/complete_ward_clover_cancellation_test.md` | 8836 | `347e7167da12a8406a0ac6d400400dad10cd97a080428e706a5bb50abedf2df6` |
| `signed/verify_complete_ward_clover_cancellation.py` | 10104 | `a20730cdbfbea27d6c0c3ead5e8da01abc5455d6ef9a21e396ae0945c4f33f77` |
| `residual/actual_endpoint_margin_scope.md` | 5979 | `b989b909019efbd41181545b434f5d08f877f439de1de65690e08ffe1359bfa7` |
| `residual/verify_actual_margin_scope.py` | 2257 | `c3b685affb398b4e0e2877c341773590b3b4e89c3afe48573fd9e7958a061eec` |

I actually ran all four programs from the repository root with
`python -I -B`, without a write option. Every replay exited zero.

| Program | Primary finite groups |
|---|---:|
| `verify_spatial_thermal_magnetic_bound.py` | 3 |
| `verify_complete_tilted_coercivity.py` | 4 |
| `verify_complete_ward_clover_cancellation.py` | 2 |
| `verify_actual_margin_scope.py` | 2 |

The total is eleven primary groups. Replays, individual assertions,
source-hash checks and counted monomials add no groups or credit.
The tilt checker uses an auxiliary full `192 by 192` Wilson matrix
on a `2^4` lattice for algebra, not an admitted physical regulator.
The Ward checker uses admitted `N=36` at one compact background,
retaining `329` cubic monomials in every one of its four outputs
at each checked representative, including both seam endpoints.
Neither checker performs the physical Haar integral. The analytic
all-cutoff arguments and the imported frequency implication are
reviewed in the manuscripts; finite checks certify neither a
signed physical margin nor an admissible mass sequence.

Signed: ChatGPT, GPT-6 Astra Pro, `/root/acceptance_audit`.
