# Independent review of the temporally projected flat-toron negative cone

Task `cliff40-16`, B08.3.3, original Wilson–Majorana route; Issue #150 and
PR #292. Human operator: Li Botao. Independent reviewer: ChatGPT
GPT-6 Astra Pro, `/root/november_relative_bridge`. Author:
`/root/uniform_lower_face`. Review date: 2026-12-02 UTC.

**Disposition: ACCEPT within the stated complete Gaussian normal-theory
scope.** The proof establishes its negative two-history numerator and
relative matrix margin after the genuine residual temporal Cartan
projection, uniformly over every noncentral spatial holonomy. The
central accumulation statement and the separate compact quartic
completion have their stated meanings. It does not establish the
unrestricted interacting numerator at the common coupling family and
does not close B08.3.3 or earn score credit by itself.

## 1. Frozen objects actually reviewed

All paths below are relative to `science-next/uniform_lower_face/`.

| Object | SHA256 |
|---|---|
| `temporal_projected_flat_toron_negative_cone.md` | `46ac8098a14cc968bf3e0331408963fb7ceea29ec596ebb45f1d24b88ba9d6bc` |
| `verify_toron_positive_complement.py` | `d89c4380cc085187a5169fdb1811ed72c94550076c682c4a4dac14986731a22b` |
| `toron_positive_complement_receipt.json` | `467a612389e419649fd94560125deb3b6b80c7563739000011b378f1938ac6a8` |
| `toron_source_pin_manifest.json` | `133eae7eae7f34e01f50e70a2015e61095012bbd00db5d1da82f2fb2d556b3cc` |
| `toron_artifact_hash_receipt.json` | `4d0b8130f527fde5ba94726ed1d3301581cb849c0742a1f9205f0197c677c498` |

The author applied two requested wording corrections before this final
freeze: absolute bounds for positive spatial mixtures use their common
probability normalization, and the all-period central accumulation
claim invokes the closed bounds of Section 8. Neither correction changes
the verifier, its result, or a source pin.

## 2. Primary-source readback

I freshly fetched and read the relevant complete source formulas at the
specified commits. Each returned content string, encoded as UTF-8, was
compared directly with the complete local cached bytes. All five were
identical. Their Git blob SHA1 values, SHA256 values, and byte lengths
also match the source manifest.

At original-repository commit
`30ef9cafee079b2ccc0cee05feab63dc65b0faeb`:

| Source | Git blob |
|---|---|
| `n1/research/openai_november_reproduction_20261201/majorana_elimination/holonomy_ward_response.md` | `baafd1f50125f471e0d3fec0c660d4e91d236751` |
| `n1/research/openai_november_reproduction_20261201/majorana_elimination/holonomy_ward_rows.cpp` | `8dcc9c3ecffc64db721528822dbaedc1573cffa9` |
| `n1/research/stage45_ordered_physical_ward_20261128/flat_holonomy_finite_part.md` | `55464c02b7d48d06a978a21a3c6223683e9952aa` |

At original-repository commit
`2c176c5f0366f673052eabea30a6cc0397d39f59`:

| Source | Git blob |
|---|---|
| `n1/research/november_b08_ward_sign_20261202/wide_negative_thermal_comparator.md` | `d3b501ffe24df72c76380287197ef331438d0868` |
| `n1/research/november_b08_ward_sign_20261202/compact_negative_thermal.md` | `7794a022b4b022d4f998f6ee786688b4a75147b1` |

The response implementation has a small-mass constructor restriction.
The new proof does not claim to execute that restricted constructor at
mass `-1/2`. It uses the explicitly displayed algebraic residues, whose
extension is justified by `A=1/2+w>0` and the exact flat Wilson singular
gap. The uniform small-mass asymptotic estimates in the older finite-part
source are not imported outside their stated domain.

## 3. Temporal measure, Laurent signs, and full field content

The gauge density in the flat finite-part source is obtained from the
gauge-orbit Jacobian and three complex transverse charged links. Their
powers combine to the inverse square of the charged temporal product.
The original oriented Majorana product contains both charged colors;
pairing their reflected spatial grids gives the two squared fermion
factors in equation (3). Neutral factors are independent of the temporal
angle. There is no missing extra temporal Haar factor after this
specified orbit reduction.

Consequently the common normalization is exactly

\[
\frac{\int_{-\pi}^{\pi} W_N(\theta)B_O(\theta,-1/2)\,d\theta_0}
     {\int_{-\pi}^{\pi} W_N(\theta)p_{-1/2}(U(\theta))\,d\theta_0}.
\]

For noncentral spatial holonomy, every charged gauge winding has modulus
strictly below one. Multiplication by any original arc in equation (4)
cancels one of the two corresponding fermion polynomial factors and
adds one gauge geometric factor. Each remaining Laurent coefficient is
nonnegative. Absolute convergence permits integration term by term;
the complete temporal integral extracts the coefficient of total
Cartan charge zero. This is the residual projection of the full normal
theory, not an assertion about the interacting local Gauss constraint.

I independently checked the forward-forward/reverse-reverse identity,
the two crossed-arc identity, and the exact real difference in equation
(19). Its numerator is

\[
(1+e^{-N\omega})(1-e^{-NE_{\rm f}})(1-\cos\theta_0),
\]

and its denominator is the product of the two positive squared
moduli printed there. Thus the same-direction integrated weight is at
least the nonnegative opposite-direction weight. This extra ordering
is essential for the sign of the folded sums; positivity alone would
not establish that step.

The pinned response and its implementation retain the four spinor
outputs, both charged colors and the neutral color, complete clover
coefficients, both gauge arcs, and both fermion arcs. In particular the
squared fermion factors have not been reduced to selected Fock states.
The exact clover variance identity gives
`C^2 <= E B (1-x^2)`, so the full-current coefficient of each orientation
is nonnegative. I checked this polynomial identity independently from
the displayed `E,B` formulas. The normalization and reflection signs
agree with the original six source rows.

## 4. The large-period matrix cone

The low-region estimates of Sections 3–6 use only the exact pole and
clover identities. The bounds `7w` and `9w`, the two electric/full
ratios, and the centered derivative interval are valid for every
twisted low momentum. The original neutral axial mode supplies the
strict lower bound in (12), independently of the spatial holonomy.

Pairing a reverse fermion with the opposite photon orientation uses
the equal integrated arc weights just proved. The coefficient exchange
between temporal spins costs at most `9/7<2`; its exponential ratio is
at most `exp(-N/5)`. The separate electric spatial-zero reverse term is
retained. The entire high-momentum complement uses all four arcs,
`N^3` momenta per color, the exact color weights summing to one, and the
pointwise multiplier bound. Its prefactor and the monotone tail bound
in (16) are sufficient at `N=4096` and thereafter.

The entrywise error matrix in (18) has squared Frobenius norm
`563/20000<1/25`. The limiting matrix has smaller singular value
`(3/8)(sqrt(5)-1)>9/20`. Therefore the full normalized matrix has
smaller singular value greater than `1/4`, and its determinant keeps
the negative sign throughout the joining segment. No temporal arc or
source term is removed from the final matrix.

## 5. Every admitted finite period and every continuous spatial twist

The exact weighted folding gives nonnegative `u_e,v_e,u_o` and hence
nonnegative `A_E,A_B`. The six neutral axial modes satisfy the original
denominator, exponential, and `tanh` bounds already at `N=36`. With
their actual neutral color weight `1/3`, they give exactly the weaker
constants in (22). The electric zero contribution is favorable.

For `x>0`, direct expansion gives

\[
2A(A-\cosh E_{\rm f})
=w^2-w+\sum_i y_i^2-\frac34,
\]

\[
2A(\cosh E_{\rm f}-\cosh\omega)
=\frac14-w^2-\sum_i y_i^2.
\]

The first identity forces `w>9/10`; the second then gives `E_f<omega`.
The opposite-direction pair in `u_o` is therefore nonpositive. The
same-direction pair is

\[
\sinh(E_{\rm f}+\omega)e^{-t(E_{\rm f}+\omega)}
\bigl(1+e^{-t(E_{\rm f}+\omega)}\bigr).
\]

The factor `1/8` in (25) is correct: `1/(4A sinh omega)` is the original
prefactor and `sinh(E_f+omega)<exp(E_f+omega)/2` supplies the other
factor `1/2`. Both pole identities were independently checked as
polynomial identities.

I audited the interval program, including the signed cosine Horner
evaluation and its explicit Taylor remainder, the Machin enclosure,
integer square roots, inverse powers, lower thermal denominators, and
every outward rounding operation. In particular the lower bound on
`cosh E_f` takes the maximum of two valid lower bounds; imposing
`w>9/10` does not assume that the independent product cell itself is
entirely in that region. Positive-spin and clover upper endpoints are
conservative on the retained part of each cell.

The centered half-cells contain each momentum for the entire continuous
twist interval. Multiplicities cover both signs and the even-period
Nyquist point correctly. The symmetric triple sum reconstructs `N^3`
ordered momenta at every period. Independent cell enclosure enlarges
the set of allowed common twists and therefore gives an upper bound.
No angular sample is being substituted for a continuous holonomy.

Independent replay command:

```text
python science-next/uniform_lower_face/verify_toron_positive_complement.py
```

Result: **PASS for all 20 periods `36,39,...,93`**, covering **6,524,820
spatial modes in 156,230 symmetric cells**. All **13 exact rational
scalar checks** passed. The complete replay JSON equals the author's
receipt after omitting only `elapsed_seconds`. The largest certified
endpoint, at `N=36`, is exactly

\[
\frac{67374051815942094181927948040013970692483}
     {89202980794122492566142873090593446023921664}
<\frac{755290}{10^9}<\frac1{20}.
\]

For `N>=96`, the analytic complete-complement bound in (23) is valid;
its base case is verified by a positive rational Taylor lower bound
for `exp(32)`, and `N^4 exp(-N/3)` decreases thereafter. Thus the finite
certificate and analytic tail cover every required period, with no
gap between them.

## 6. Absolute margin, relative margin, and mixtures

Combining the complete positive complement with the six neutral modes
gives `L_E,L_B <= -(1/28) N^(-4)2^(-t)`. The full two-history algebra is

\[
P=4(A_B L_E+A_E L_B)
\le-\frac1{105}N^{-8}2^{-2t}.
\]

Each factor is an already integrated source row. The proof does not
replace the two independent histories by a fieldwise determinant.

The shifted-shell count in Section 8.4 is valid for every centered
fractional grid. Its bound `6(2q+3)^2<=150q^2` follows by covering the
six unit-thickness faces of the sup-norm shell; overlaps only enlarge
the estimate. The central shell uses at most 27 points. Together with
the original zero mode, the exact total budget is `69080181<2^27`.
The differentiated budget is below `2^33`. The determinant-to-Frobenius
bound then yields the claimed strict normalized singular floor
`2^(-69)` for every admitted period.

A common positive spatial mixture is normalized by its total vacuum
weight. Bounds on the folded rows, raw norms, and derivatives therefore
pass to that probability mixture before the products are formed. If
this common normalization is omitted, every raw row acquires the total
weight and `P` acquires its square; the normalized derivative matrix is
unchanged. The corrected text states this explicitly.

## 7. Central degeneration and exact scope

At central spatial holonomy the unnormalized temporal Gaussian vacuum
integral diverges. The proof neither declares it finite nor assigns it
a conditional value. The curvature factor controls the normalized
rows for each fixed period as the center is approached. The neutral
floors prevent vanishing row norms. The closed all-period inequalities
then pass to every convergent central accumulation row and give the
strict floor `(1/210)2^(-61)>2^(-69)`. The stronger `1/4` cone passes
to those accumulation rows only in the separately stated large-period
range.

The central compact quartic calculation is a different, explicitly
imported object. Its electric and magnetic zero-mode coefficients are
the ones in the pinned compact source; they are favorable in the same
folded signs. No unique limit of the divergent standalone Gaussian
conditional integral is needed to use that compact theorem.

The verified result therefore supplies a complete projected normal-theory
negative comparison family with exact uniform margins. A comparison of
the unrestricted nonlinear signed source integrals to this family is
still absent. In particular, subtracting a finite-part coefficient is
not a positive mixture. No B08.3.3 sign, common-coupling theorem, or
numerical score increment follows from this review alone.
