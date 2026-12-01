# Independent review: the complete finite-width history Hessian gap

Human operator: Li Botao. Independent AI reviewer: ChatGPT GPT-6 Astra Pro,
agent quartic_full_space_review. Author reviewed: ChatGPT GPT-6 Astra Pro,
agent quartic_reference_review. Date: 24 November 2026
(America/Los_Angeles). Issue 68; Wilson–Majorana C15 continuation.

**Decision: accepted at the precise compatible-flat-center scope below.**
This is a distinct mathematical and code review. It is not external human
refereeing, a formal proof certificate, or milestone completion.

## 1. Frozen inputs and the operator being bounded

| Reviewed file | Git blob |
| --- | --- |
| finite_width_history_gap.md | 8bca15678792323d49c5b171f44abab11be1d988 |
| full_history_hessian.md, the imported forest estimate and coordinate convention | 7fefcf15ebb0215e77f2e655091c63d14645ae9a |
| verify_dissipation.py | a2a23808db681cda54dc5e91076c09bceebeb617 |
| dissipation_certificate.json | 4a05a08fa8bb17565bbe4557691e4c91baec7bea |

The complete normalized-kernel quadratic identity is equation (1) of
[the pinned PR53 source][normalized], Git blob
08ca9cdd30a2344023b9245ffccded14507944ad. The compact one-step forest
estimate is recorded immediately before equation (7a) in
[the pinned PR71 source][forest], Git blob
1a8c3ae8c26ab2b3ebcdd6bb74a28cb717da6775. I independently fetched both
files at their exact commits and verified their original Git blobs.
Their local input mirrors now have exactly the same bytes; an additional
final newline in the initial mirrors was corrected before acceptance.

The center must be the nested staircase of a flat terminal field, or a
compatible full gauge transform of that history. All fundamental
plaquettes are identity and every one of the 81 paths agrees with its
outgoing center link. Independently flat layers with a mismatch do not
satisfy the asserted quadratic identity. The final tangent is fixed at
zero. Every compatible flat holonomy is allowed.

Use exactly the author's existing tangent fields, residuals, path means,
variance, and relative forest coordinates. The dimensionless Hessian is
the Hessian of the complete scalar action

\[
 S_W(U_0)+\sum_{i,e}V_g(U_{i+1,e},U_i)
\]

in those coordinates, with every original Haar measure held fixed.
Its quadratic form is

\[
 w^TH_gw=\|dA_0\|_2^2+\sum_i\|r_{i+1}\|_2^2
       +\kappa\sum_{i,e}\operatorname{Var}_r p_r(A_i),
 \qquad \kappa=1-(\log Z)'(4/g^2)>0.
\]

All norms are the original, unnormalized Pauli square sums. The inverse
acts on the complete independent internal forest coordinate block.
The invertible coordinate decomposition retains the original gauge-orbit
variables and their Haar integrations separately; it does not assign
positive eigenvalues to redundant orbit directions.

## 2. Complete flux identity, multiplicities, and the three-tile strip

I checked the ordered connector, straight triple, and reverse connector
before summing the four outgoing path means. At a common offset the
connectors cancel exactly, leaving the boundary of the translated
three-by-three square. Thus each full coarse curvature row has 729
fine-plaquette occurrences of weight \(1/81\), giving row sum nine.
For any fixed original fine plaquette, choosing the two tile offsets
determines the four block residues and the coarse root uniquely.
There are exactly nine such choices, giving column sum \(1/9\).
These are occurrence counts, including quotient coincidences.

For the author's row deficit, expansion gives exactly

\[
 \operatorname{Deficit}_p
 =\frac19\sum_{r,s,t}\|F_{p;r,s,t}\|^2-\|(dBA)_p\|^2,
 \qquad
 \sum_p\operatorname{Deficit}_p
 =\|dA\|_2^2-\|dBA\|_2^2.
\]

The factor \(1/9\) is essential: the average in the squared differences
is \((dBA)_p/9\), and every original fine plaquette has nine occurrences.
This proves the exact nonnegative deficit on the entire curvature space.

For each positive orientation \(\mu<\nu\), the actual offset
\(\widehat\nu\) path minus the zero-offset path is

\[
 p_{\widehat\nu,\mu}-p_{0,\mu}
 =-\sum_{s=0}^2(dA)_{\mu\nu}(3X+s\widehat\mu).
\]

The minus sign agrees with the positive plaquette orientation. These
are exactly the three occurrences with offset zero and second tile
offset zero in that same row. Therefore

\[
 \sum_{s=0}^2
 \left\|(dA)_{\mu\nu}(3X+s\widehat\mu)
                  -\frac{(dBA)_p}{9}\right\|^2
 \le9\operatorname{Deficit}_p,
\]

\[
 \left\|\sum_{s=0}^2(dA)_{\mu\nu}(3X+s\widehat\mu)
                       -\frac{(dBA)_p}{3}\right\|^2
 \le27\operatorname{Deficit}_p.
\]

Two applications of the elementary square inequality now give

\[
 \|(dBA)_p\|^2
 \le18\|p_{\widehat\nu,\mu}-p_{0,\mu}\|^2
       +486\operatorname{Deficit}_p,
 \qquad
 \|p_{\widehat\nu,\mu}-p_{0,\mu}\|^2
 \le162\operatorname{Var}_r p_{r,\mu}.
\]

An outgoing edge in direction \(\mu\) is used once for each
\(\nu>\mu\), hence at most three times. Summing all six positive
orientations proves

\[
 487\|dBA\|_2^2
 \le486\|dA\|_2^2+8748\sum_e\operatorname{Var}_r p_r.
\]

No field equation, chosen momentum, or chosen color is used in this
step. Repeated physical plaquettes retain their individual occurrence
weights throughout the squared-deviation estimate.

## 3. Arbitrary flat holonomies and compatible forest frames

On the integer cover a flat connection admits parallel frames.
Both the complete contour identity and the selected strip then become
the displayed ordinary linear sums, in a common row frame. Passing
back to periodic coordinates multiplies each occurrence by its full
adjoint parallel transport. These transports preserve the Pauli norm.
Consequently the first term in the summed deficit is still exactly
the complete fine curvature square, even when occurrences share a
physical plaquette and have different winding transports.

I added a separate exact check that retains each coefficient's original
periodic fine edge **and its integer deck winding**. It verifies the
identities before substituting any holonomy. The commuting deck
translations may then be replaced by the complete commuting unitary
adjoint holonomies of any flat periodic connection. An arbitrary
compatible local gauge transform gives additional orthogonal changes
of the row and edge frames, preserving every identity and norm.
This does not require choosing one color or making the local link
matrices commute in periodic gauge coordinates.

For the forest estimate, a parent frame change lifts constantly on
each child cell. It preserves that child's already fixed forest.
Both a relative link and its staircase comparator receive the same
endpoint transformations, so the relative Pauli coordinate changes
only by an orthogonal adjoint conjugation. The original one-step
compact chord estimate therefore linearizes at these centers to

\[
 \|w_i\|_2^2
 \le3408\bigl(\|dA_i\|_2^2+\|r_{i+1}\|_2^2\bigr).
\]

The numerical conversion is exactly
\(1704\times(1/2)/(1/4)=3408\): the Wilson and residual energy
coefficients are one half, while the fundamental chord square has
Pauli coefficient one quarter. No nested-frame amplification is
introduced into this local norm estimate.

## 4. Residuals, geometric summation, and the full gap

The complete coboundary has absolute row sum four and column sum six
with occurrence multiplicity, so \(\|d\|^2\le24\), also with unitary
transports. For every full residual, Young's parameter \(1/972\) gives

\[
 \|dA_{i+1}\|_2^2
 \le\frac{973}{974}\|dA_i\|_2^2
     +\frac{8757}{487}\sum_e\operatorname{Var}_r p_r(A_i)
     +23352\|r_{i+1}\|_2^2.
\]

I verified the coefficients directly:

\[
 \frac{973}{972}\frac{486}{487}=\frac{973}{974},
 \qquad
 \frac{973}{972}\frac{8748}{487}=\frac{8757}{487},
 \qquad973\cdot24=23352.
\]

Summing the recurrence, keeping the initial curvature and the
nonnegative terminal curvature, gives

\[
 \sum_{i=0}^{j-1}\|dA_i\|_2^2
 \le974\|dA_0\|_2^2
     +17514\sum_{i,e}\operatorname{Var}_r p_r(A_i)
     +22744848\sum_i\|r_{i+1}\|_2^2.
\]

Here the exact reciprocal contraction deficit is 974. Combining
this with the complete forest estimate adds one to the last
coefficient, and proves

\[
 H_g\ge
 \frac{I}{3408\max\{22744849,17514/\kappa\}}
 =\min\left\{\frac1{77514445392},
                    \frac{\kappa}{59687712}\right\}I.
\]

This is a bound on the entire stated internal Hessian, uniform in
depth, volume, and compatible flat holonomies at each common
positive width. It is stronger than evaluating a particular slow
history vector.

## 5. The actual scalar-weight Hessian and the coupling interval

The same pinned normalized-Hessian source imports equations (8)–(9)
of [the exact normalizer proof][normalizer], Git blob
f60db8b4414337a3043aaf3f4ee9b10dd9dce3ec. I read that source as well.
Its analytic logarithm remainder on the complex disk of radius
\(t/4\) is bounded by \(4/t\), so Cauchy's derivative bound is
\(16/t^2\). For \(t=4/g^2\) and \(0<g\le1/4\), this gives

\[
 \kappa\ge\frac{3g^2}{8}-g^4\ge\frac{5g^2}{16}.
\]

The exact scalar weight is the exponential of minus the displayed
action divided by \(g^2\), times field-independent common-path
constants. Its Hessian is therefore \(g^{-2}H_g\), and

\[
 \|(g^{-2}H_g)^{-1}\|_{2\to2}
 \le\max\left\{\frac{77514445392}{16},
                       \frac{955003392}{5}\right\}
 =4844652837.
\]

The uniformity in this last formula includes the entire interval
\(0<g\le1/4\), in the original Pauli coordinates. It does not assert
a coupling-independent gap for the dimensionless Hessian itself.
Holding Haar measures fixed is part of the definition: no local
Lebesgue Jacobian, fermionic determinant, or integrated connected
covariance is included in this Hessian.

## 6. Independently executed exact controls

I ran the author's program from a temporary directory and compared
its regenerated certificate byte for byte with the frozen certificate.
It passed: 5,832 complete path words, 108 coarse-curl coefficient
identities, 108 selected strips, and 78,732 filling occurrences.
All displayed rational constants are checked by exact arithmetic.

The separate reviewer program and its deterministic certificate are:

| Independent artifact | Git blob |
| --- | --- |
| [verify_dissipation_winding_review.py](verify_dissipation_winding_review.py) | 1e1b8c58d14d71be678c0726587f860549eb0285 |
| [dissipation_winding_review_certificate.json](dissipation_winding_review_certificate.json) | 1a0fa21051d65995d47ce96086b8fc08c36b38c2 |

Executed command:

```text
python next45_reference/verify_dissipation_winding_review.py
```

It passed on coarse quotient periods \((1,1,1,1)\), \((1,2,1,2)\),
and \((2,2,2,2)\): 18,468 complete paths at distinct lifted roots,
126 full curl identities, 126 full strip identities, and 91,854
filling occurrences. Every original fine-plaquette column occurs
exactly nine times. All four winding directions are retained.

In the period-one quotient all six complete curl rows remain nonzero
as formal winding expressions, although all six become zero after
trivial-holonomy substitution. Thus this check specifically verifies
the winding coefficients that a periodic scalar incidence check
would cancel. These finite identities support the all-period
geometric proof; they are not numerical evidence for a nonlinear
spectral claim.

## 7. Accepted consequence and remaining scope

The supplement proves a full conditional gauge-history Hessian gap at
compatible flat centers, with every original path, color, winding,
and independent internal coordinate retained. The positive variance
in the actual normalized kernel supplies the strict curvature
dissipation that prevents accumulation with history depth.

The theorem does not yet provide a common nonlinear chart, a
locality bound for the inverse, complete rooted background Taylor
coefficients, signed Majorana normalization, the physical prefactor,
or membership of the complete compensated output in the original
next-input class. It supplies no assertion at independently
mismatched flat layers or arbitrary curved centers. These are
necessary limits on the accepted statement. C15 remains open.

[normalized]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/092c9c7f927597f95352c0433c7549a3b147bb6f/n1/research/october_ym_majorana_20261124/gauge_running/normalized_history_hessian.md
[forest]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9936bbf2469acf8295cfacbb925a3bef6c35e0a1/n1/research/c15_axis_quartic_20261125/continuation/grouped_history_complement.md
[normalizer]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/092c9c7f927597f95352c0433c7549a3b147bb6f/n1/research/stage35_followup_20261124/kernel_normalization/exact_normalization.md
