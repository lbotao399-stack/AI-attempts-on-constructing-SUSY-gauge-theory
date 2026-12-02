# Complex source completion and mixed halo bounds under inward transport

2 December 2026. Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra
Pro, `/root/thermal_relative`. Task `cliff40-16`, Issue 150. The real
complete-current inward-contraction argument was independently obtained
by `/root/temporal_actual_test`. This note supplies the complex-coefficient
completion and the mixed same-cut consequences.

Every source below is the original complete two-step source. All four
output spinor rows, the full canonical density, its differentiated and
higher Fock terms, both thermal arcs and the antiperiodic trace are
retained. The estimates concern actual positive current forms of the
original signed theory. They do not establish its Ward numerator sign.

## 1. Exact complex-coefficient adjunction

Use the source-plane conventions of [plane], Sections 2 and 6, and the
normalization of [cut]. In particular,

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
\widehat T=T/\|T\|_{\rm kin},\qquad
\Phi=v_1\chi^E+v_2\chi^B.
\tag{1}
\]

The coefficient-conjugate source is the same complete source expression
with coefficients \(\overline{v_1},\overline{v_2}\). It is denoted
\(\overline\Phi\) below; this notation conjugates the two scalar
coefficients, not the physical fields. The pinned exact adjunction is

\[
T_{\Phi_a}^{\dagger}
=\sum_b(-C\gamma_0)_{ab}T_{\overline\Phi_b}.
\tag{2}
\]

The original matrix \(-C\gamma_0\) is unitary. Taking the adjoint of
each whole propagated source, and then using this matrix on the complete
output row, proves

\[
\sum_a\|\widehat T^{s/2}T_{\Phi_a}\widehat T^{u/2}\|_2^2
=\sum_a\|\widehat T^{u/2}T_{\overline\Phi_a}
                         \widehat T^{s/2}\|_2^2.
\tag{3}
\]

Here \(s,u\) are nonnegative arc exponents. All products are
Hilbert--Schmidt: the complete source itself is Hilbert--Schmidt by
[plane], equation (2), and every displayed transfer power is bounded.
Thus (3) does not invoke an inverse transfer or a missing domain
extension.

The full source-plane Gram at exchanged arc lengths is the transpose of
the original Gram. Equation (2) alone does not make its off-diagonal
entry real, and does not identify a general complex source with its own
coherent adjoint. No additional antiunitary symmetry is presumed here.

## 2. The exact inward bound for arbitrary complex coefficients

For \(0\le k\le N/6\), nonnegative full spectral weights and Holder's
inequality give log convexity between the original arc pair and its
exchange. Applying the weighted arithmetic--geometric mean inequality
after that interpolation gives the explicit bound

\[
\begin{aligned}
&\sum_a\left\|
\widehat T^{(t-2)/2+k}T_{\Phi_a}
\widehat T^{(N-t-2)/2-k}\right\|_2^2\\
&\quad\le
\left(1-\frac{6k}{N}\right)
\sum_a\left\|\widehat T^{(t-2)/2}T_{\Phi_a}
\widehat T^{(N-t-2)/2}\right\|_2^2\\
&\qquad\quad+\frac{6k}{N}
\sum_a\left\|\widehat T^{(t-2)/2}T_{\overline\Phi_a}
\widehat T^{(N-t-2)/2}\right\|_2^2.
\end{aligned}
\tag{4}
\]

To check the interpolation coefficient, the first original exponent
\(t-2\) moves to \(t-2+2k\), and its exchanged endpoint is
\(N-t-2\). The fraction traveled is
\(2k/(N-2t)=6k/N\), exactly as in (4).

Adding (4) to the identical inequality with the scalar coefficients
conjugated proves contraction of the sum of the two actual current
norms:

\[
\begin{aligned}
&\sum_a\left(
\left\|\widehat T^{(t-2)/2+k}T_{\Phi_a}
\widehat T^{(N-t-2)/2-k}\right\|_2^2
+\left\|\widehat T^{(t-2)/2+k}T_{\overline\Phi_a}
\widehat T^{(N-t-2)/2-k}\right\|_2^2\right)\\
&\quad\le\sum_a\left(
\left\|\widehat T^{(t-2)/2}T_{\Phi_a}
\widehat T^{(N-t-2)/2}\right\|_2^2
+\left\|\widehat T^{(t-2)/2}T_{\overline\Phi_a}
\widehat T^{(N-t-2)/2}\right\|_2^2\right).
\end{aligned}
\tag{5}
\]

This is an auxiliary sum of complete positive forms, not a replacement
of a Ward source by a different field. For real coefficients the two
summands are identical. Dividing (5) by two then gives contraction with
coefficient one relative to the original source alone. In particular,
for the actual full current \(\chi=\chi^E+\chi^B\),

\[
\boxed{
\sum_a\left\|\widehat T^{(t-2)/2+k}T_{\chi_a}
\widehat T^{(N-t-2)/2-k}\right\|_2^2
\le
\sum_a\left\|\widehat T^{(t-2)/2}T_{\chi_a}
\widehat T^{(N-t-2)/2}\right\|_2^2,
\quad0\le k\le N/6.}
\tag{6}
\]

The proof uses the complete spectral sum, including equal energies and
both orientations. It is not a restriction to selected eigenvectors.

## 3. The same spatial moment constant on the entire inward strip

Every shifted exponent pair in (4) has sum \(N-4\), and each exponent
is at least \(t-2\). The complete inverse-source moments of [plane],
equation (2), therefore give the same energy upper bound as its equation
(27). Each original unpropagated left and right logarithmic energy has
mean at most \(N^3(2640+80\log\beta)\). Exponential tilting decreases
the mean of their combined exponent, so its propagated mean is at most
\((N-4)N^3(2640+80\log\beta)\). Dividing by the minimum shifted
exponent bounds the propagated sum of the two energies. The coefficient
is at most
\[
\frac{N-4}{t-2}=3+\frac6{N-6}\le\frac{16}{5}.
\]
This applies separately to \(\Phi\) and \(\overline\Phi\), whose
complete inverse-source bounds are the same. Spatial translation and proper cubic covariance
are unchanged, since only powers of the original transfer have moved.

Consequently [plane], equation (29), and every spatial counting step in
[halo] hold in each shifted source's own positive norm with their
original constants. At \(m=-1/2\), \(\beta=4\log N\), let \(F\) be a
positive bounded multiplier at the same potential-centered cut with

\[
0\le F\le
e^{-2\alpha\operatorname{dist}(x,\text{spatial halo})}I,
\qquad\alpha>0.
\tag{7}
\]

The distance and six-link spatial halo in (7) are exactly those of
[halo]. The multiplier may act on the full canonical Fock space and on
the complete output spinor. The pointwise inequality is in that full
space. Its expectation in each shifted source norm is at most one and
at most

\[
\begin{aligned}
115200\bigg[&1680
+\frac{674e^{-2\alpha}}{1-e^{-2\alpha}}
+\frac{90e^{-2\alpha}(1+e^{-2\alpha})}
        {(1-e^{-2\alpha})^2}\\
&+\frac{4e^{-2\alpha}(1+4e^{-2\alpha}+e^{-4\alpha})}
        {(1-e^{-2\alpha})^3}\bigg]
\frac{\frac{16935}{2}+6\log(13/2)+3\log1536
+\frac{521}{2}\log(4\log N)}{12\log N}.
\end{aligned}
\tag{8}
\]

No temporal plaquette estimate is included in (8).

## 4. Mixed original-current and transported-current forms

In this section the inner product of two displayed source columns
always includes the sum over all four original output rows and the full
Hilbert--Schmidt trace. Take any \(j,k\in[0,N/6]\). Cauchy--Schwarz in
the positive multiplier form gives

\[
\begin{aligned}
&\left|\left\langle
\widehat T^{(t-2)/2+j}T_\chi
\widehat T^{(N-t-2)/2-j},\;
F\widehat T^{(t-2)/2+k}T_\chi
\widehat T^{(N-t-2)/2-k}
\right\rangle_2\right|\\
&\quad\le
\left\|F^{1/2}\widehat T^{(t-2)/2+j}T_\chi
\widehat T^{(N-t-2)/2-j}\right\|_2
\left\|F^{1/2}\widehat T^{(t-2)/2+k}T_\chi
\widehat T^{(N-t-2)/2-k}\right\|_2.
\end{aligned}
\tag{9}
\]

Apply (8) to each factor in its own norm, and then (6). The ratio of
(9) to the original complete squared norm is bounded by the minimum
of one and the explicit expression (8). This includes \(j=0\), hence
the exact mixed form between the original propagated current and any
inward-transported complete current.

For a finite list of scalar coefficients \(c_k\), with every listed
shift in \([0,N/6]\), the complete coherent combination obeys

\[
\begin{aligned}
&\left\|F^{1/2}\sum_k c_k
\widehat T^{(t-2)/2+k}T_\chi
\widehat T^{(N-t-2)/2-k}\right\|_2^2\\
&\quad\le
\left(\sum_k|c_k|\right)^2
\left(\sum_a\left\|\widehat T^{(t-2)/2}T_{\chi_a}
\widehat T^{(N-t-2)/2}\right\|_2^2\right)
\times\min\{1,\text{the explicit expression in (8)}\}.
\end{aligned}
\tag{10}
\]

Every cross term in this combination remains; the triangle inequality
prices them rather than removing them. For a general complete matrix
multiplier whose squared pointwise norm is bounded by the exponential
in (7), use its adjoint times itself in place of \(F\) for the squared
norm and the mixed form of two multiplied currents. A *linear* mixed
form containing just one such multiplier instead has the square root
of the factor in (8), by ordinary Cauchy--Schwarz. These are distinct
estimates.

For arbitrary complex \(\Phi\), the identical proof applies to the
sum of the \(\Phi\) and \(\overline\Phi\) positive forms in (5).
Equation (4) also retains the exact separate coefficient weights if
only one of these forms is required. No comparison of two unrelated
source directions or condition number for their Gram is assumed.

## 5. Exact ordered placement and the remaining restriction

For a multiplier acting diagonally on the output row, the left side
of (9) is exactly the absolute value of

\[
\sum_a\operatorname{Tr}\left[
\widehat T^{N-t-2-j-k}T_{\chi_a}^{\dagger}
\widehat T^{(t-2)/2+j}F
\widehat T^{(t-2)/2+k}T_{\chi_a}\right].
\tag{11}
\]

The corresponding complete output-column formula covers a general
spinor multiplier. Formula (11) follows by cyclicity only, with the
original order of the multiplier and source unchanged. Its two
source-to-source arc lengths depend on \(j+k\). Keeping the *original*
separation while moving the multiplier inside that arc requires
\(j+k=0\). Both shifts are inward only when \(j=k=0\).

There is a useful finite-distance collar after the whole source has
already moved inward. At an inward center \(k\), choose a displacement
\(u\) with \(|u|\le k\) and \(k+|u|\le N/6\). Both shifts
\(k+u\) and \(k-u\) then lie in the proven interval. Equations
(8)--(9) bound the exact complete form

\[
\sum_a\operatorname{Tr}\left[
\widehat T^{N-t-2-2k}T_{\chi_a}^{\dagger}
\widehat T^{(t-2)/2+k+u}F
\widehat T^{(t-2)/2+k-u}T_{\chi_a}\right]
\tag{12}
\]

by the original current norm times the minimum of one and (8).
The two current centers in (12) have separation \(t+2k\), exactly.
Thus this collar costs no additional relative norm factor, but it is
not a collar at the original separation \(t\).

More explicitly, reaching the short-arc reflection cut from the source
would require \(k=-(t-2)/2\); reaching the long-arc reflection cut
would require \(k=(N-t-2)/2\). The first is negative. The second
exceeds \(N/6\) because
\((N-t-2)/2-N/6=(t-2)/2>0\). Neither is supplied by (6).

Thus the original fixed-separation recentering factor in [cut] remains
unpaid. The present bounds cover whole inward source transport and
same-cut multipliers, including their exact mixed forms in the original
current normalization. They do not move a multiplier from inside the
two-step source through an inverse transfer, identify differentiated
or point-split cubic Ward marks with that multiplier, or prove
\(P_N(-1/2,4\log N)<0\). No score change is requested.

## 6. Both original readouts and a frozen positive reader weight

The concurrent [four-reader theorem][readers] retains the same source,
inverse-source, energy and spatial moment constants for

\[
\Phi=[(v_1I+v_3\gamma_0)\chi^E
      +(v_2I+v_4\gamma_0)\chi^B].
\tag{13}
\]

Its exact coherent adjunction sends the full coefficient vector to

\[
(v_1,v_2,v_3,v_4)
\longmapsto
(\overline v_1,\overline v_2,-\overline v_3,-\overline v_4),
\tag{14}
\]

followed by the same original unitary output matrix. This is an
involution, and it preserves the squared coefficient norm. Equations
(3)--(5) therefore hold on the entire four-column plane when the
coefficient-conjugate partner in those equations is replaced by the
complete source with coefficients (14). The shifted energy calculation
in Section 3 is also unchanged, now using [readers], equations (3) and
(6). Consequently the same spatial halo bound applies separately to
both members of this pair and to their completed sum.

Real coefficients alone do not make a general four-column source its
own adjoint partner: (14) still reverses the last two coefficients.
This matters for the actual sign criterion of [orientation], Section
6. Keep its original scalar readers at the prescribed clock \(t\),
and suppose its required strict inequality
\(G_+>|\partial_0^c c_1|\) has been proved. The matrix
\(G_+I+(\partial_0^c c_1)\gamma_0\) is then strictly positive.
Its full positive square root is the real combination of \(I\) and
\(\gamma_0\) in [orientation], equation (27). Equation (14) changes
that square root into the positive square root of
\(G_+I-(\partial_0^c c_1)\gamma_0\).

The weight is frozen at this original clock throughout the following
transport. In the original normalization, log convexity gives the
exact relative estimate

\[
\boxed{\begin{aligned}
&\frac{\displaystyle\sum_a\left\|
\left([G_+I+(\partial_0^c c_1)\gamma_0]^{1/2}
T^{(t-2)/2+k}T_\chi T^{(N-t-2)/2-k}\right)_a
\right\|_2^2}{N^3 Z_N W}\\
&\qquad\le
\left(\frac{G_+c_2-(\partial_0^c c_1)c_1}{W}\right)^{6k/N}\\
&\qquad\le
1-\frac{6k}{N}
+\frac{6k}{N}\frac{G_+c_2-(\partial_0^c c_1)c_1}{W},
\qquad 0\le k\le N/6.
\end{aligned}}
\tag{15}
\]

Here \(W=G_+c_2+(\partial_0^c c_1)c_1\) is precisely the original
positive weighted-current reading in [orientation], equation (24).
All scalar readers in (15) are evaluated at \(t\). The first
denominator is its actual complete squared norm. No readout is
recomputed at the shifted clock. The positive full operator comparison
also gives

\[
\frac{G_+c_2-(\partial_0^c c_1)c_1}{W}
\le\frac{G_++|\partial_0^c c_1|}{G_+-|\partial_0^c c_1|}.
\tag{16}
\]

Thus the condition-number bound is the right side of (16) raised to
the power \(6k/N\), or its weaker convex-combination version from
(15). It is not automatically one. The sharper ratio printed in (15)
can be kept if the actual readers are controlled. A fixed unitary
readout preserves a norm, but the positive square root of this weight
is a nonunitary sum of the two original readouts.

The slope inequality, control of the ratio in (15), and the complete
heavy residual estimate in this *same* weight remain separate physical
requirements. A constant-one unweighted contraction cannot be
substituted into [orientation], equations (23)--(26). For a real
complete changed mark with either sign of the coherent adjunction,
the same frozen-weight reflection interchanges the plus and minus
weights. Hence a bound for only one of its weighted original norms does
not imply constant-one control of its inward weighted norms: the
reflected-weight ratio or its condition-number upper bound must be
retained.

## 7. A complete Ward-defect halo corollary with its unpaid source ratio

The original physical strip theorem [strip], equations (12)--(15),
retains the full point-split cubic source and every internal contact.
Its proof applies at the present mass, as checked in the companion
`complete_ward_temporal_transport.md`. At \(m=-1/2\), it gives

\[
T_{B_0}^{(4)}
=-\frac12\left(T^2\gamma_0T_{\chi^B-\chi^E}^{(2)}
               -\gamma_0T_{\chi^B-\chi^E}^{(2)}T^2\right)
+\frac12TT_\chi^{(2)}T.
\tag{17}
\]

This is an equality of the complete integrated physical strip
operators. It is not an equality of unintegrated field polynomials or
of coincident additional source products.

Let \(1<k\le N/12\). Propagating (17) with arc exponents
\(t+2k-4,N-t-2k-4\) leaves exactly the two current columns with shifts
\(k+1,k-1\), coefficients \(-1/2,+1/2\), and source
\(\gamma_0(\chi^B-\chi^E)\), plus the full-current column with shift
\(k\) and coefficient \(1/2\). Every one of these shifts is inward.
The coefficient one-norm of the derivative pair is exactly one.

Apply (10) to that pair. Independently, the complete centered derivative
bound in `complete_temporal_source_padding.md`, equation (11), and
\(0\le F\le I\), give the derivative coefficient
\(2(k-1)^{k-1}/(k+1)^{k+1}\). Taking the smaller bound for the pair
and then the triangle inequality with the remaining full current gives

\[
\begin{aligned}
&\frac{\displaystyle\sum_a\left\|
\left(F^{1/2}T^{(t+2k-4)/2}T_{B_0}^{(4)}
T^{(N-t-2k-4)/2}\right)_a\right\|_2^2}
{N^3Z_Nc_2(t)}\\
&\quad\le\Bigg[
\frac12\sqrt{\min\{1,\text{the expression in (8)}\}}\\
&\qquad+\sqrt{\min\left\{1,\text{the expression in (8)},
2\frac{(k-1)^{k-1}}{(k+1)^{k+1}}\right\}}
\left(\frac{\displaystyle\sum_a\left\|
T^{(t-2)/2}T_{(\chi^B-\chi^E)_a}^{(2)}
T^{(N-t-2)/2}\right\|_2^2}{N^3Z_Nc_2(t)}\right)^{1/2}
\Bigg]^2.
\end{aligned}
\tag{18}
\]

The multiplier in (18) satisfies the same full pointwise condition
(7); it need not commute with \(\gamma_0\). Conjugating it by that
unitary matrix preserves its scalar bound. Equation (18) therefore
keeps every cubic and differentiated contribution through the exact
strip identity (17), and retains every cross term through its norm
bound. The complete \(\chi^B-\chi^E\) to \(\chi^B+\chi^E\) ratio is
printed explicitly and remains unbounded by a useful uniform constant.
The source clock is \(t+2k\), and the estimate is unweighted in the
original current readers. Neither the fixed-clock placement nor the
positive-reader requirements in Section 6 are removed by (18).

## Immutable sources and verification

The source-plane proof is read at PR 292 head
`7afea40e945d02113c0045ad58025cbc67d4ed1d`, Git blob
`2a8f3caa952f006a14ecb0e413dc485b4f856846`. The two spatial/temporal notes
are read at the same immutable commit. The exact verifier accompanying
this note checks full four-output adjunction, coefficient conjugation,
complex Gram transposition, the signed four-reader involution, frozen
positive reader weights and their exact reflected endpoints, the mixed
trace ordering, the full coherent combination, the complete Ward halo
corollary and positive-form Cauchy--Schwarz. It also checks exact
diagnostics against unsupported single-complex-source and single-weight
constant-one contraction claims. Its finite
matrices test these algebraic implications; they are not lattice
current replacements or interacting Haar calculations.

The full-source replay command is

```text
python3 -I -B verify_complex_and_mixed_temporal_bounds.py --source-cache source_cache --output complex_and_mixed_temporal_bounds_receipt.json
```

It passed 1,200 exact assertions, including 24 source-byte checks. The
receipt explicitly records whether the optional source-byte audit was
performed; this run rehashed all eight immutable source files listed in
`complex_mixed_temporal_source_manifest.json`.

[plane]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7afea40e945d02113c0045ad58025cbc67d4ed1d/n1/research/november_b08_ward_sign_20261202/negative_mass_source_plane_coercivity.md
[cut]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7afea40e945d02113c0045ad58025cbc67d4ed1d/n1/research/november_b08_ward_sign_20261202/current_normalized_heavy_halo/geometry/temporal_cut_comparison.md
[halo]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7afea40e945d02113c0045ad58025cbc67d4ed1d/n1/research/november_b08_ward_sign_20261202/current_normalized_heavy_halo/geometry/current_spatial_halo.md
[readers]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e29f4c008f45ef84958ac43ecf7689e26127646a/n1/research/november_b08_ward_sign_20261202/gram_changed_source_20261202/reader_closed_current_gram.md
[orientation]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e29f4c008f45ef84958ac43ecf7689e26127646a/n1/research/november_b08_ward_sign_20261202/gram_changed_source_20261202/residual_gram_ward_orientation.md
[strip]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7e9f165bab5eae628409d158ba6c9ec9f38cc2ce/n1/research/cliff40_20261126/15/b08_defect/strictness/full_ward_defect_adjoint.md
