# Cross-review of the actual source placement

Task `cliff40-16`, Issue 150, PR292. Human operator: 李博滔 / Li Botao.
Reviewer: OpenAI ChatGPT, GPT-6 Astra Pro, `/root/null_reader_algebra`,
2026-12-02. This reviewer authored `transverse_heavy_residual.md` and
therefore does **not** independently review that theorem. This is a
separate mathematical cross-review of `/root/transverse_physical_bound`'s
companion and a source-placement comparison with the two concurrent
PR292 suppliers. It does not duplicate the independent review by
`/root/null_reader_review`.

## 1. Reviewed bytes and conclusion

The companion `same_cut_transverse_curvature.md` was read in full, including
the final complete-clover and contraction qualifications. Its frozen bytes
are 22,464 bytes, SHA256
`546e5d42c89642e289069f873f5bdeb49fb31ff78ce5d1df995e9d9b506bdc70`.
The reviewed verifier, receipt and eight-source manifest have SHA256,
respectively:

- `92fc114e70205a3cdd42e8b6a93ad62e93c7ea6f279b0134bfdbd2754020983f`;
- `60c115feeda73331db958326db2e63f2061e7f5e78f14b5c3bcc85aa532a0929`;
- `69bfdcb7f79828ae096c62f282bfec93739ff12e5851d724bfb8a1235af73809`.

The two concurrent suppliers were retrieved and read at the immutable
PR292 head `adc7d29c6d646b400995891e069f0dcb967f2a25`. Both are in
`n1/research/november_b08_ward_sign_20261202/`:

| Source | Bytes | Git blob | SHA256 |
|---|---:|---|---|
| [complete_density_transfer_identity.md][density] | 23,873 | `4f815b2979b61e060ebbb6e5665692b1b1a53fe1` | `efa2ea12048da11f1a621cc8742b82535dc62c68aef2f45c73fd1d8bfd82456c` |
| [complete_electric_outer_cut_coercivity.md][coercivity] | 20,538 | `9d2c37f1ecb3ae4d803d21a0ff0206a3ea02f2c7` | `e86e3892efac98380d9a9dd8f7477242e91f82e3cb6cb72864430c09bfe91d1f` |

Both Git blobs, SHA256 values and byte lengths were recomputed from the
retrieved original files. The frozen core used for the comparison is
`transverse_heavy_residual.md`, SHA256
`5ab2915bc595e475221d755be5502d6fc62f91b502e0e23a1b90be9fa0d8ee6d`.

**Conclusion:** the companion's stated same-cut bounds and scalar
coefficient proof pass this mathematical review. The new suppliers do
not identify the complete internal heavy residual with those controlled
columns. In particular, commuting a spectral multiplier with the Ward
weight is insufficient to make its contraction descend through the exact
null subtraction. The remaining term is displayed in Section 3 below.
No original signed Ward inequality or score increment follows from this
review.

## 2. Complete auxiliary clover calculation and its contraction scope

The companion keeps all four clover leaves and both orientations with
coefficient `1/8`. For every complete SU(2) leaf,

\[
(U_p-U_p^\dagger)^\dagger(U_p-U_p^\dagger)
=4\left[1-\left(\tfrac12\operatorname{tr}_{\mathbf2}U_p\right)^2\right]I_2.
\]

Cauchy--Schwarz over the four complete leaves contributes `4/64`;
the displayed identity therefore gives exactly the coefficient `1/4`
in the companion's (8b). Each leaf expectation is bounded by its mean
deficit times two minus that mean. The increasing branch requires
`epsilon<=1`; for `epsilon>=1` the universal bound is one. The proof
does not insert an upper bound into the decreasing branch.

The complete clover is traceless and anti-Hermitian. For SU(2), its
square `F_ij^dagger F_ij` is a scalar multiple of the auxiliary identity.
Hence the complete auxiliary trace is zero even when the physical
source on the two sides differs. Pointwise spatial unitary conjugation
preserves this trace and this square. This justifies the stated
orthogonality and transported bound without asserting that a
field-dependent transported source remains in the four-reader plane.
The forward difference costs four, the centered difference one, and
the complete sum over three spatial Clifford planes costs nine.
Consequently the three-plane forward difference costs thirty-six,
as the final companion now explicitly states.

For the full source in its (8d), the original Ward square is exactly

\[
\frac{\det\bigl[G_+G+(\partial_0^c c_1)H\bigr]}{W}.
\]

Its coefficients are constants with respect to the gauge integration.
The original four-reader potential bound therefore applies with the
same constant. Tensoring with the complete auxiliary identity multiplies
this square by two. Thus the companion's determinant-relative version
of (8b) is valid at the specified outer cut.

There is a precise limit to this auxiliary conclusion. A fixed linear
contraction of the auxiliary matrix has norm bounded by its ordinary
Hilbert--Schmidt coefficient norm, since

\[
\left|\operatorname{tr}_{\mathbf2}
  \bigl[(\text{fixed coefficient matrix})^\dagger F_{ij}\bigr]\right|^2
\le
\operatorname{tr}_{\mathbf2}
  \bigl[(\text{fixed coefficient matrix})^\dagger
        (\text{fixed coefficient matrix})\bigr]
\operatorname{tr}_{\mathbf2}(F_{ij}^\dagger F_{ij}).
\]

This proves an upper bound for that scalar multiplier times the already
formed source. Exact auxiliary null orthogonality need not survive this
different contraction; a subsequent orthogonal subtraction only lowers
the norm. The original curvature source contracts curvature color with
an open gluino color row. That operator is not obtained by applying a
fixed auxiliary contraction to curvature tensored with an already
color-contracted current. An exact source identity or a bound for the
complete color-open contraction remains necessary. The final companion
states this limitation explicitly after (8e).

The Bessel argument in the companion's (9)--(14) also checks: strict
positivity of the ratio derivative gives its strict quadratic bound;
the elementary second comparison is non-strict at `beta=2`; and the
lower barrier has derivative difference `3/(4 beta^2)>0` at a contact.
Thus the actual scalar coefficient is strictly between zero and
`1/(2 beta)` for every `beta>=2`. Its square improves by a factor four.
Its source remains the original electric source with its original gamma
placement.

Finally, the complete Gaussian-slice selection rule in Section 5 is exact:
the full transfer preserves the three occupation patterns, elementary
rows flip one occupation, and both terms of the differentiated row flip
all three. Every indicated mixed two-arc trace is therefore zero. This
auxiliary example supplies no statement about an omitted term in the
original Wilson ensemble.

## 3. Exact null leakage of the concurrent spectral contraction

The complete-density supplier's (16)--(17) and (22) give actual
ordered-pair multipliers in the original two-arc norm. At `m=-1/2` the
electric multiplier has norm at most one and the spatial multiplier at
most two. The native temporal-spin block factors commute with the
original Ward weight. These are useful full-source bounds, retaining
both coherent orders and the entire spatial expression (15).

For the following calculation every norm is the original Ward norm

\[
\|\Phi\|^2
=\langle\Phi,[G_+I+(\partial_0^c c_1)\gamma_0]\Phi\rangle_t,
\]

with the strictly positive definite weight
`G_+ > |partial_0^c c_1|` and `W>0`. The notation `Phi_perp` denotes exactly
the constant null subtraction already used in the core theorem:

\[
\Phi_\perp=\Phi-\gamma_0\chi\,
\frac{\langle\gamma_0\chi,
 [G_+I+(\partial_0^c c_1)\gamma_0]\Phi\rangle_t}{W}.
\]

Let the words “spectral multiplier” in the next equations denote any
linear operator on the complete ordered-pair and output-spinor space
which is a contraction in this same norm. In particular, they can denote
the actual electric multiplier in the density supplier's (22). Linearity
gives the exact identity

\[
\begin{aligned}
(\text{spectral multiplier}\,\Phi)_\perp
={}&(\text{spectral multiplier}\,\Phi_\perp)_\perp\\
&+\frac{\langle\gamma_0\chi,
 [G_+I+(\partial_0^c c_1)\gamma_0]\Phi\rangle_t}{W}
 (\text{spectral multiplier}\,\gamma_0\chi)_\perp.
\end{aligned}
\tag{1}
\]

The contraction assumption and the triangle inequality therefore imply

\[
\begin{aligned}
\|(\text{spectral multiplier}\,\Phi)_\perp\|
\le{}&\|\Phi_\perp\|\\
&+\frac{|\langle\gamma_0\chi,
 [G_+I+(\partial_0^c c_1)\gamma_0]\Phi\rangle_t|}{W}
 \|(\text{spectral multiplier}\,\gamma_0\chi)_\perp\|.
\end{aligned}
\tag{2}
\]

The remaining squared factor is exactly

\[
\begin{aligned}
&\|(\text{spectral multiplier}\,\gamma_0\chi)_\perp\|^2\\
&=\|\text{spectral multiplier}\,\gamma_0\chi\|^2
-\frac{|\langle\gamma_0\chi,
 [G_+I+(\partial_0^c c_1)\gamma_0]
 (\text{spectral multiplier}\,\gamma_0\chi)\rangle_t|^2}{W}.
\end{aligned}
\tag{3}
\]

It is a weighted variance for the real diagonal multiplier in (22),
not a term set to zero by commutation with the spin weight. The quotient
contraction
`||(spectral multiplier Phi)_perp|| <= ||Phi_perp||` for every complete
`Phi` holds precisely when this multiplier preserves the one-dimensional
span of `gamma_0 chi`. Sufficiency follows from (2); necessity follows
by choosing `Phi=gamma_0 chi`. Pair-dependent transfer eigenvalue factors
do not supply this line-invariance condition by themselves.
At the semidefinite boundary admitted by the core theorem, equations
(1)--(3) remain valid in the Ward seminorm, but the necessity statement
means preservation of the null line modulo the kernel of that weight.

In particular, when `Phi=gamma_0 chi^E`, the first term of (2) is
exactly

\[
\left\{\frac{\det[G_+G+(\partial_0^c c_1)H]}{W}\right\}^{1/2},
\]

but the coefficient of the second is
`|<chi,[G_+ I+(partial_0^c c_1) gamma_0] chi^E>_t|/W`.
Discarding this term would incorrectly replace a full-source contraction
by a transverse one. Multiplying the entire density identity by `gamma_0`
does not remove it, because the native multiplier already commutes with
`gamma_0`. The same observation applies to the spatial multiplier after
division by its bound two.

No new finite test count is claimed for (1)--(3): they are exact linearity,
orthogonal-subtraction and Cauchy--Schwarz calculations in the original
complete weighted space.

## 4. What the new outer-cut coercivity does provide

The concurrent coercivity supplier's (2) bounds the complete electric
differential middle at the outer cut, including the full variable metric,
density connection and cubic terms. Its (36)--(40) apply to every source
in the same four-reader plane. They therefore apply to the complete
transverse electric source as well. With the original normalization, the
electric-middle theorem is applied to every fully propagated source
column after the square root of the original Ward weight is applied to
its source output. Both the complete electric-middle output and the
complete original source output are summed independently; no diagonal
identification of those two output indices is made. The resulting
outer-cut electric-middle form is bounded below by

\[
\left[\frac{27}{416}\frac{(1-\epsilon)^2}{\epsilon}-2^{96}\right]
 N^3\frac{\det[G_+G+(\partial_0^c c_1)H]}{W},
\tag{4}
\]

where `epsilon` has exactly that supplier's original plaquette-expectation
meaning. A positive upper estimate for `epsilon` can be inserted into the
decreasing factor only in the domain stated there. Including the original
electric prefactor `1/beta` divides (4) by `beta^2`.

This is a valid determinant-relative outer-cut lower estimate. The
supplier's Section 9 explicitly does not identify its middle acting on
an already propagated column with the actual middle inside the electric
mark. Nor is a lower estimate for that electric-middle form an upper
estimate for the complete heavy residual. The density supplier's rooted
spatial Wilson/pairing expression (15) is still present and remains
nonzero even for flat links at nonzero momentum. No plaquette bound
controls it by the above factorization.

Both suppliers preserve the original normalization and both arcs, and
both state their remaining placement conditions. After their complete
identities are included, the actual signed endpoint still requires a
bound for the complete ordered transverse remainder, including the
null leakage (3) where applicable, or a direct signed estimate. This
review leaves the physical acceptance criterion and score unchanged.

[density]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/adc7d29c6d646b400995891e069f0dcb967f2a25/n1/research/november_b08_ward_sign_20261202/complete_density_transfer_identity.md
[coercivity]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/adc7d29c6d646b400995891e069f0dcb967f2a25/n1/research/november_b08_ward_sign_20261202/complete_electric_outer_cut_coercivity.md
