# Matched finite Wilson BV–Ward defect pilot

Issue 149, task `cliff40-15`. Original theta-zero Wilson–Majorana B08.3.
Human operator: Li Botao. Actual AI system: ChatGPT, GPT-6 Astra Pro.
Scientific parent: PR 219, commit
`cf04f3e55e27f4948e592b68417876e33a29ad59`, tree
`9a43dba02d745ee335ab9bdf45a4da23f3d2e754`.
Independent branch: `work/149-bv-ward-20261129`, stacked on
`work/149-oriented-mass-20261129`.

**Result:** an exact first-SUSY-ghost/source BV defect match on the
original thermal Wilson measure, a compatible exact temporal block,
and an explicit shared-contraction/conditioning comparison. The
reviewed score remains `1011/25=40.44`; no new completion credit is
claimed. The target `40.45` is not established.

The original parameters remain

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le1/2592,\qquad g_N^2=1/\log N,\qquad\beta_N=4\log N.
\]

The original compact Haar measure, oriented Majorana Pfaffian, all
four spinor outputs, clover leaves, cubic source terms, both readouts,
original probe, antiperiodic continuation, two thermal arcs and all
normalization contacts are retained. The products defining the signed
numerator and determinant retain two independent histories; their
squared residual uses four.

## 1. Exact BV coefficient and its original Ward normalization

The auxiliary antifield Hamiltonian `H_xi` generates the original odd
Wilson variation `Q_xi`. The spinor ghost `xi` is commuting and
antiperiodic. The odd external probe source `eta` is placed on the
left, so `eta chi(0)` is even. The Haar/Berezin BV Laplacian `Delta`
includes the noncommuting link-frame correction. Its square is zero;
omitting that correction fails the explicit finite check.

With these definitions, the term linear in the SUSY ghost and probe
source, after setting antifields to zero, is exactly

\[
\boxed{
\left[\Delta e^{-S_{\rm total}+\eta\chi_a(0)+H_\xi}
\right]_{\eta,\ \text{linear in }\xi,\ *=0}
=e^{-S_{\rm total}}
\bigl[(Q_\xi S_{\rm total})\chi_a(0)-Q_\xi\chi_a(0)\bigr].
}
\]

The complete Haar and Berezin integrations give the ordered original
Ward law. At the original separated cut, the probe contact vanishes
by disjoint support. Removing the displayed `xi^T C` from the original
variation gives the exact readout `(s_i+b_i+m c_i)/g`. Multiplication
by the same bare `g` gives

\[
s_i+b_i+m c_i=0,\qquad i=1,2.
\]

The derivation also retains both insertion contacts when a second
odd source generates the current. The full point-split cubic action
term, Pfaffian-minor derivatives, mass score and explicit coupling
derivative are included.

[Complete BV calculation](bv/matched_finite_bv_stokes.md).

## 2. Compatible block and the retained contacts

At every spatial site, combine the original temporal links from zero
to one and one to two into their product. Integrate the second link,
all spatial links at time one, and all `12 N^3` Majorana coordinates
on that slice. The product-Haar identity and its cotangent lift are
exact. The probe's electric clover crosses this block, so its source
transport is substantive. All remaining source coefficients and
induced interactions are retained.

The complete fine Wilson matrix obeys

\[
\frac{D_{ff}+D_{ff}^\dagger}{2}
=(1+m)I+\frac12\sum_{i=1}^3(2-T_i-T_i^\dagger)
\ge(1+m)I,
\qquad
\boxed{\|D_{ff}^{-1}\|\le\frac{2592}{2591}.}
\]

The subscripts refer only to the full integrated slice. This bound
holds on every original gauge field, throughout the original mass cap
and along the prescribed coupling trajectory. It conditions that fine
block; the physical response determinant remains unbounded away from
zero at a mass with the required residual.

Exact BV pushforward commutes with `Delta`. The resulting source
coefficient contains the conditional fine contraction, all source
means, the fine Pfaffian, its derivative and the complete remaining
minor families. Normalized derivatives also retain the original
partition contact. No inverse of the full physical Wilson matrix
is required on its kernel strata.

[Complete temporal block and contact calculation](blocking/compatible_temporal_bv_block.md).

## 3. Actual reused Pfaffian families and conditioning

After the same valid integrations by parts, both methods can use one
full oriented Pfaffian and a four-column solve against the identical
probe. The three complete sink matrices, with centered differences
combined exactly, have twelve rows. The full covariance block has
forty-eight entries; the six original traces use twelve entries in
the pinned charge/spin frame while retaining every spinor output.
This is an evaluation procedure, not a claim of minimal complexity.

Before this integrated reuse, both methods require vacuum, two-gluino
and four-gluino sectors, including the source contacts. Their complete
mass response adds the six-gluino sector. Two cubic defects with a
mass insertion can require eight gluinos. The BV expression does not
remove any of these physical families.

The executed finite Wilson fixture has geometry `3 x 1 x 1 x 1`, all
36 Majorana coordinates, the cap mass `1/2592`, exact noncommuting
SU(2) links, the original Clifford frame, complete clovers and the
antiperiodic seam. Its eight test rows are the two complete four-spinor
`chi` sources. Independent bordered Pfaffians verify

\[
1+28+70+28+1=128
\]

even-subset coefficients, all nonzero on this fixture. They reuse one
vacuum Pfaffian and twenty-eight covariance entries. The corresponding
unreused expansion has

\[
28+70\cdot3+28\cdot15+105=763
\]

Wick monomials. These are not 763 independent calculations. The
128/28 counts describe those eight complete source rows, not the
whole cubic-defect workload. The actual cubic link response is
checked separately in the packet.

That separate check evaluates all fifteen active link/color derivatives
and every entry of their complete four-by-four ghost/probe response.
It retains the actual Wilson gauge force from all eighteen plaquettes,
the Majorana shift, the cubic insertion, all clover derivatives and
the complete Pfaffian response. Its exact counts are 132 derivative
matrix-pair occurrences, 62 distinct pairs, and
`132 x 16 x 3 = 6336` generated Wick summands before zero simplification.
The reference checks independently evaluate fifteen full vacuum and
fifteen bordered Pfaffian derivatives, caching 218 distinct minors.
The same full covariance and vacuum Pfaffian are reused throughout.

[Actual cubic, gauge-force and source-response calculation](blocking/actual_wilson_cubic_response.md).

For this fixed-field method fixture, exact dyadic readout centers
with individual error `2^(-256)` give a quotient error below
`2^(-240)` and each error relative to the same `c_2^2` below
`2^(-245)`. The full exact centers and radii are recorded. These
conditional values are not integrated physical endpoint evidence:
the short-period source supports overlap, the spatial volume differs
from `N^3`, and no gauge quadrature was performed.

[Contraction reuse, all normalization contacts and certified error formulas](comparison/reused_pfaffian_cost_and_error.md).

## 4. Finite QME data and the trajectory still required

The zero-source first-ghost defect of this pilot is

\[
\left.\Delta e^{-S_{\rm total}+H_\xi}\right|_{*=0,
\ \text{linear in }\xi}
=-e^{-S_{\rm total}}Q_\xi S_{\rm total}.
\]

The physical Wilson breaking is retained. A separate calculation
evaluates its complete point-split cubic polynomial at identity links
with full spinors on two neighboring sites at the original cut. All
forty-two nonzero ordered coefficients are recorded; one coefficient is
exactly `-g/2=-1/(2 sqrt(log N))` for every original admissible period
and mass. This proves that the first-ghost defect of the stated pilot
is not identically zero. The full clover probe and its conditional
determinant vanish at that background, so this witness supplies no
mass-tuning evidence.

[Actual Wilson pointwise defect witness](bv/pointwise_wilson_defect_witness.md).

An exact finite quantum master completion would require additional matched symmetry,
ghost/antifield and density data. The existing periodic vacuum-germ
and native four-corner results do not supply them for this global
thermal Wilson law. The scope statement allows a larger ghost phase
space with additional divergence terms if those are actually
constructed and matched.

The integrated Stokes coefficient is zero at every bare mass. It
therefore leaves the original mass equation exactly

\[
P=m\widehat\delta+\widehat b_1\widehat\tau_2
                      -\widehat b_2\widehat\tau_1,
\qquad
\mathfrak m=\frac{P}{\widehat\delta}.
\]

No actual masses have been obtained with

\[
\boxed{
|m_N|\le1/2592,\qquad\beta_N=4\log N,\qquad
\delta_N(m_N)\ne0,\qquad
N\mathfrak m_N(m_N)\longrightarrow0.
}
\]

The exact block preserves `P`, `delta` and `c_2` after complete
integration. A useful approximate block evaluation still needs a
signed center and a rigorous remainder relative to those same
quantities. Neither the finite match nor the uniform fine inverse
bound provides that estimate.

[Exact mass-scope calculation](trajectory/matched_defect_and_physical_mass.md)
and [audit of the missing finite BV data](inputs/legacy_bv_scope_audit.md).

## 5. Independent contact cross-check and review

PR 220 is inspected only at commit
`75d13e5d1a19dd5830762c0c648e2f8fa5a73e82`. The joint density
contact gives the original gluino minus its two covariant temporal
neighbors; the retained boundary row supplies those neighbors. Their
sum is the original full source. This checks the contact convention
without providing a cancellation of the entire mark.

[Read-only cross-check](crosscheck/independent_contact_crosscheck.md).
PR 220's branch and every inherited research packet are preserved.
The scoring ledger, assessments, acceptance map and obstruction
register are unchanged.

All scientific and scope reviews in this packet are separately
attributed internal AI reviews. They are not external human
refereeing or formal proof-system certificates. The frozen manifest
binds the exact source, proof, code and review bytes. Its read-only
replay command is

```sh
python3 -I -B n1/research/cliff40_20261126/15/b08_bv_ward_20261129/verify_packet.py --replay
```

The full original `N=36` interacting gauge integral is unevaluated.
No actual sign or admissible-family leaf is discharged by this packet.

The declared exact method groups are

\[
11+1+3+1+5=21:
\]

the matched BV algebra, the actual pointwise Wilson defect witness,
the compatible block, the complete actual link/source response, and
the shared Pfaffian/conditioning calculation. Source-byte checks and
independent replays of these groups are recorded separately. The
independent acceptance decision remains zero new credit.
