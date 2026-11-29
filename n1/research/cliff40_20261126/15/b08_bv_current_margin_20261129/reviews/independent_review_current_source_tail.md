# Independent internal analytic review of the current, source, and tail proofs

Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/staple_tensor_extension`.
Human operator: Li Botao. This is internal AI review, not external human
refereeing or formal verification. It reviews work by other attributed
authors; it does not count the reviewer's selected-link extension as
independently reviewed.

## Inspected immutable bytes

| File | SHA-256 |
|---|---|
| `current/full_degree_staple_obstruction.md` | `4285de6d04faab89b7af717ae6e2368acfb21aff83219af7e868aef28534bf14` |
| `current/verify_full_degree_staple_norm.py` | `927f2207cfc19c75d6c38b5f74bde358726808188bbe8cabf36bdb88d2e54b23` |
| `current/full_degree_staple_norm_receipt.json` | `a9c89b9ce70d3cd3977e3b833115c25ca6ff72223c2555aeec567223de34ab6d` |
| `source/complete_current_center_blocks.md` | `050ad60a697239454d82469d7d4ebe1313271a9fd274008aa079fffce5db95e9` |
| `source/verify_complete_current_blocks.py` | `eb202f8134d1cb851ce4e0c89cd5296ef7d34be38b684b08dcd33686ae742137` |
| `tail/contracted_gauge_remainder.md` | `5f6f96f8a5bda08720ac580f086fe72b44e7307eb056f5f773ddf7b9cab82f9b` |
| `tail/verify_contracted_gauge_remainder.py` | `dc08ceaf73600c9c08a9ac33818b8ea68529d17e12f949d9e57ba8f719022181` |

The first three files were inspected in the reviewer's sibling workspace
`current_audit`; the remaining files were read from the existing candidate
packet without modifying it. The companion JSON records those exact
input paths, byte lengths, hashes, and the successful read-only replays.

## 1. Full degree-thirteen functional norm

The matrix coefficients of every SU(2) representation with label from
zero through thirteen span the complete degree-thirteen polynomial
space. Rotating the actual staple by a left quaternion multiplication
preserves that entire space and Haar measure. Orthogonality against the
central exponential therefore gives the exact functional norm in
equation (4), with coefficient `2n I_n(r)/r`; there is no missing
representation-dimension factor. Parseval gives the denominator
`I_1(2r)/r` in equation (7).

The integral prefactor in equation (8) was checked at orders one and
two and against the general half-integer factorial formula. Differentiating
the normalized integral gives precisely `I_(n+1)/I_n`, whose derivative
is the positive variance of the interval variable. Products of these
ratios establish the monotonicity of every high/low coefficient ratio.
The positive infinite series and its derivative converge on compact
positive radial intervals, which justifies the finite/tail quotient
comparison.

The proof correctly compares the finite functional norm at the actual
staple length with its value at `6beta_N` before using a fractional
norm loss. A uniform fractional loss down to a zero actual staple
would be false; no such assertion occurs in the inspected proof.
The exact rational endpoint in equation (12) and the `11/12` bound
were independently recomputed by splitting all fourteen terms into
their even and odd lists and using positive Bessel-series intervals.
The original author's read-only receipt replay also passed.

The tensor product norm in equation (15) is valid even though the
complete Pfaffian source couples selected links. The absence of a
plaquette containing two selected links factorizes the integration
functional, not the physical source. Cauchy--Schwarz on the remaining
links retains the actual unweighted complete-source second moment.
The strict current-margin obstruction follows from comparison with a
positive term in the declared scalar error budget. The proof explicitly
distinguishes that budget from the actual signed error. Its all-period
scope and zero acceptance credit are justified.

## 2. Complete source blocks

The four ordered original clover paths have the stated canonical
anchors and retain their different transports and coefficients.
The source leaf counts and their coherent-square counts check exactly:

\[
24(3N^3\cdot16+6N^3\cdot4)=1728N^3,
\]

\[
24\cdot6N^3\cdot4=576N^3,\qquad
24\cdot12N^3\cdot4=1152N^3,
\]

\[
24(6N^3\cdot16+12N^3\cdot4)=3456N^3.
\]

The geometric probe and sink edges are disjoint at the prescribed
cut. Distinct probe/sink boundary pairs have distinct link-center
characters. The complementary Pfaffian and every adjoint transporter
are invariant under all those signs, so unmatched Haar bilinears
vanish exactly. The fixed-field spinor conjugation proof in PR #229
does not move gauge links or plaquette labels and therefore applies
to each complete block. Signed corner cross terms inside each block
must remain; the inspected proof preserves them.

All weight-sector averages and the correlated squared remainder are
exact changes of integration variables, with every source block kept.
The four terms in the error correlation survive. The full/full term
has plaquette coefficient `beta_N(1+z_p)`, so the same disjoint batch
remains valid with zero or doubled plaquette couplings. The source
moment formula and weight-error formula retain their distinct meanings.
The source-specific Cauchy bound does not itself establish positivity.

Mass insertion has no center charge. A link derivative commutes with
the center changes, while each gauge-force insertion changes the
boundary by its actual plaquette boundary. Equations (20)--(26)
retain these contacts and the original normalization derivative.
The unweighted mixed-center cancellation is never transferred to
the physical Wilson-weighted centers.

## 3. Contracted gauge remainder

For each selected edge, the complete `k`-plaquette conditional squared
norm is bounded by the radial integral at `k beta_N`. Telescoping a
mixed star leaves five complete factors beside the one plaquette
error, giving `6q(a_5+5q)` for the star error. Conditional norms
multiply because the selected stars contain disjoint integration
variables. Their remaining coefficients may be coupled; the bounds
are uniform in those remaining variables.

The grouped difference-of-powers formula in equation (8) follows from
the split into the remaining-plaquette error and the star-product
error. The ratio `a_5/a_6 <= (6/5)^(3/4)` follows by the stated
monotone positive radial integral. Equation (16) divides two explicit
upper scales and is correctly not interpreted as a relative bound
against an actual norm or physical current.

The fixed-cutoff pointwise positivity of the finite plaquette kernel
is justified: the exact kernel is at least `N^-8`, whereas its absolute
character remainder is below `N^-128`. The ensuing relative gauge-
weight error leaves the complete signed Pfaffian source inside its
integral. It does not control that signed integral relatively.

The exact source-weighted error square in equation (22) has the
required coefficients `1,-2,1`, actual staples `2v,v,0`, and complete
source polynomials in every term. Formal differentiation occurs
before staple substitution; no spurious factors of two enter. The
two-history expression keeps the histories independent. The 39
unpaired and 63 paired single-history families are valid counts of
bilinear families, not operation counts or proof of a speedup.
Weighted off-diagonal entries remain signed and are not assigned
the unweighted cancellation.

## 4. Actual replays and acceptance

The following read-only commands were executed successfully:

```sh
python3 -I -B current/verify_full_degree_staple_norm.py
python3 -I -B source/verify_complete_current_blocks.py
python3 -I -B tail/verify_contracted_gauge_remainder.py
```

They reported respectively two, seven, and four declared groups.
These are replays of their authors' groups; they add no new primary
scientific groups. The reviewer's separate multivariate Haar and
Bessel computations support the analytic review, without claiming
a physical current, numerator, or determinant evaluation.

Decision: accepted as bounded mathematical and computational method
results with the stated limitations. No actual signed endpoint,
possible-zero determinant margin, or small-ratio tuned family is
established. New completion credit is zero; reviewed score remains
`1011/25=40.44`. The ledger and direct Ward line remain unchanged.
