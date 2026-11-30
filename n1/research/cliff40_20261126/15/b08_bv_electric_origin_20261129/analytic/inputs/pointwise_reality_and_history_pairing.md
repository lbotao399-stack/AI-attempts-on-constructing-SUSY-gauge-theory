# Real complete Haar bilinears and exact history pairing

Author: ChatGPT, GPT-6 Astra Pro, internal agent `/root/signed_centers_39`, for Li Botao.
Input: PR 228, `0325a3c896573496f97788d120467392999c42d0`.
Scope: the original Wilson–Majorana source polynomials and the auxiliary
Haar error Gram, with the original two independent gauge histories.
This packet does not evaluate a physical signed endpoint or award credit.

## 1. Reality holds before gauge integration

The pinned current convention uses real adjoint link matrices, real clover
color coefficients, real mass, and real thermal seam signs. In the original
four-spinor frame the full matrix `gamma_1 gamma_3` satisfies

\[
(\gamma_1\gamma_3)^* =\gamma_1\gamma_3,
\qquad (\gamma_1\gamma_3)^2=-1,
\qquad \det(\gamma_1\gamma_3)=1,
\tag{1}
\]

\[
(\gamma_1\gamma_3)\gamma_\mu^*(\gamma_1\gamma_3)^{-1}
=\gamma_\mu,
\qquad
(\gamma_1\gamma_3)^TC(\gamma_1\gamma_3)=C,
\qquad [\gamma_1\gamma_3,\gamma_0]=0.
\tag{2}
\]

Complex conjugation therefore acts only on the spinor coefficients. At
every site and color perform the full Berezin change of variables by
`gamma_1 gamma_3`. Its Jacobian is one by (1); (2) restores the same
original action and both readout matrices `C` and `C gamma_0`. The gauge
field is fixed by this argument: no link inversion, gauge transformation,
time reflection or interchange of the two thermal arcs occurs.

All matrices in a clover spinor row are products of the original Clifford
matrices with real scalar coefficients. Thus the same change restores
the complete `chi`, `partial_0^c S_0` and `partial_0^c T_0` rows. Real
linear shifts and the centered difference commute with conjugation.
The point-split cubic insertion transforms by the same rule because its
two additional spinors occur in the original `C X D_W` bilinear.
The original mass insertion `Sigma` and every ordered real link derivative
also commute with the argument. Every source and insertion contact is
retained.

Consequently, for **each original gauge field**, including every kernel
stratum of the full or retained Wilson matrix,

\[
\widehat c_i(U)^*=\widehat c_i(U),\qquad
\widehat s_i(U)^*=\widehat s_i(U),\qquad
\widehat\tau_i(U)^*=\widehat\tau_i(U),\qquad i=1,2.
\tag{3}
\]

Here these are the complete unweighted Berezin polynomials of PR 228,
before gauge integration. The proof is a change of all original
Grassmann coordinates, hence requires no inverse or nonzero Pfaffian.
Exact fine elimination preserves (3) after its full source coefficient
is recombined into the original polynomial. The statement is not about
an individual rational factor on a fine chart.

Every one of the thirteen complete Haar bilinears in PR 228, equation
(12d), is therefore real. Its seven off-diagonal entries remain signed.
The thirteen family evaluations remain thirteen: the result removes the
need to carry seven independent imaginary outputs, not the work of
evaluating the real signed integrals.

## 2. Pair the two exchanged histories before bounding

The original two-history numerator and determinant kernels are exactly
those in PR 228, equation (12a). Their gauge weight, and the difference
between an exact product weight and a common finite product weight, are
unchanged by exchanging `U_1` and `U_2`. Hence replacing either kernel
inside such an integral by the arithmetic mean of its values at
`(U_1,U_2)` and `(U_2,U_1)` leaves that **entire integral** unchanged.
Both original independent histories are still integrated over their
complete domains.

The original current identity holds already in the source polynomials:

\[
\widehat s_1(U)=\partial_0^c\widehat c_2(U)-2\widehat\tau_1(U),
\qquad
\widehat s_2(U)=\partial_0^c\widehat c_1(U)-2\widehat\tau_2(U).
\tag{4}
\]

The derivative in (4) shifts the original sink while keeping the same
probe and the same gauge field; it is not a mass or gauge derivative.
Substituting (4) in the **paired kernel** cancels its complete
electric-electric terms before taking a norm:

\[
\begin{aligned}
&\frac{P(U_1,U_2)+P(U_2,U_1)}2\\
&=\frac12\bigl[
(\partial_0^c\widehat c_1)(U_1)\widehat\tau_1(U_2)
+(\partial_0^c\widehat c_1)(U_2)\widehat\tau_1(U_1)\\
&\hspace{24mm}
-(\partial_0^c\widehat c_2)(U_1)\widehat\tau_2(U_2)
-(\partial_0^c\widehat c_2)(U_2)\widehat\tau_2(U_1)
\bigr].
\end{aligned}
\tag{5}
\]

No electric-magnetic sign follows from (5). It is an exact cancellation
of terms whose full integrated contribution was already zero.

## 3. The sharper signed error Gram before using source support

Attach the superscript `paired` to the inherited Haar Gram when both
entries in its kernel vector are replaced by the arithmetic means just
described. Attach `difference` when they are replaced by the corresponding
half differences. Exchange of the two Haar histories makes the cross
integral between these two vectors zero. Therefore

\[
\mathcal K^{\mathrm{Haar}}
=\mathcal K^{\mathrm{Haar,paired}}
+\mathcal K^{\mathrm{Haar,difference}},
\qquad
0\preceq\mathcal K^{\mathrm{Haar,paired}}
\preceq\mathcal K^{\mathrm{Haar}}.
\tag{6}
\]

These are matrices of complete signed source polynomials, not physical
Pfaffian measures. Their diagonal quadratic forms are nonnegative as
Haar absolute squares; their off-diagonal values remain signed.

The brackets below have exactly the meaning of PR 228, equation (12d):
the product of two complete unweighted Berezin polynomials, integrated
over one shared **auxiliary** gauge field. Equation (3) permits removal
of complex conjugation in the next display. Direct multiplication yields

\[
\begin{aligned}
2\mathcal K^{\mathrm{Haar,paired}}_{11}
={}&\mathcal K^{\mathrm{Haar}}_{11}
+\langle\widehat s_2\widehat\tau_1\rangle_{\mathrm{Haar}}^2
+\langle\widehat s_1\widehat\tau_2\rangle_{\mathrm{Haar}}^2\\
&-2\langle\widehat s_2\widehat\tau_2\rangle_{\mathrm{Haar}}
\langle\widehat s_1\widehat\tau_1\rangle_{\mathrm{Haar}},\\[1mm]
2\mathcal K^{\mathrm{Haar,paired}}_{22}
={}&\mathcal K^{\mathrm{Haar}}_{22}
+\langle\widehat c_1\widehat\tau_2\rangle_{\mathrm{Haar}}^2
+\langle\widehat c_2\widehat\tau_1\rangle_{\mathrm{Haar}}^2\\
&-2\langle\widehat c_1\widehat\tau_1\rangle_{\mathrm{Haar}}
\langle\widehat c_2\widehat\tau_2\rangle_{\mathrm{Haar}},\\[1mm]
2\mathcal K^{\mathrm{Haar,paired}}_{12}
={}&\mathcal K^{\mathrm{Haar}}_{12}
+\langle\widehat s_2\widehat\tau_2\rangle_{\mathrm{Haar}}
\langle\widehat c_1\widehat\tau_1\rangle_{\mathrm{Haar}}\\
&-\langle\widehat s_2\widehat\tau_1\rangle_{\mathrm{Haar}}
\langle\widehat c_2\widehat\tau_1\rangle_{\mathrm{Haar}}\\
&-\langle\widehat s_1\widehat\tau_2\rangle_{\mathrm{Haar}}
\langle\widehat c_1\widehat\tau_2\rangle_{\mathrm{Haar}}\\
&+\langle\widehat s_1\widehat\tau_1\rangle_{\mathrm{Haar}}
\langle\widehat c_2\widehat\tau_2\rangle_{\mathrm{Haar}}.
\end{aligned}
\tag{7}
\]

For six arbitrary real polynomials, formula (7) would require eight
additional real bilinears: all four `s_i tau_j` and all four `c_i tau_j`.
Together with the original thirteen these are the twenty-one entries
of their symmetric Gram. **For the actual original separated sources,
Section 4 below evaluates all eight in terms of the original thirteen.**
No additional family or higher link integration degree is required.

Every signed error estimate obtained by Cauchy–Schwarz from a symmetric
two-history gauge remainder may now use
`K^(Haar,paired)` in place of `K^(Haar)`. In particular PR 228, equation
(12c), remains valid with this replacement and with its **same** positive
denominator `(Z_N c_2)^4` on the matrix bound. The two normalized errors
remain divided by `(Z_N c_2)^2`. A character remainder may have either
sign; its exact squared Haar norm instead supplies the Cauchy factor,
with the same paired Gram. No normalization by an approximate current
or vacuum integral is made.

## 4. Exact center contractions close the original thirteen families

Under independent link center signs `U_e -> z_e U_e`, all adjoint
transports and every complete vacuum or complementary Pfaffian remain
unchanged. A single fundamental clover leaf on a geometric plaquette
`p` acquires the product of the four signs on its boundary. A complete
two-source polynomial is a sum over one probe leaf and one sink leaf,
with a coefficient invariant under all these center signs. This remains
true before or after exact fine integration, without dividing by a
retained Pfaffian.

Expand a Haar bilinear into these **complete** leaf terms and average
the center signs first. A term survives only if the boundary of the
four selected plaquettes vanishes modulo two. On the original periodic
hypercubic lattice `N>=36`, a nonempty closed set of at most four distinct
elementary plaquettes is impossible: each of the four edges of one
plaquette would require a different further plaquette. This is the pinned
PR 228 center lemma. Consequently the four selected plaquettes must
pair as equal geometric plaquettes. The probe and sink link supports
are disjoint at `t=N/3`, so a probe leaf cannot pair with a sink leaf.
The two probe leaves must describe the same geometric plaquette, and
the two sink leaves must describe the same geometric plaquette.

Repeated descriptions from different clover base corners are combined
with their complete signed coefficients. Equality of geometric
plaquettes is a selection rule only; it does not replace those
coefficients or their Pfaffians by positive weights.

The original identities are `S_0=gamma_0(chi^B-chi^E)` and
`T_0=gamma_0 chi^E`. Thus `s_i+tau_i` is exactly the readout of
`partial_0^c(gamma_0 chi^B)`. Its sink leaves are spatial plaquettes
on slices `t-1` and `t+1`. The sink leaves of `tau_j` are temporal
plaquettes. The sink leaves of `c_j` are either spatial plaquettes
on slice `t` or temporal plaquettes adjacent to that slice. These
statements include all four backward and forward clover paths and
every spatial translate. A spatial clover path never changes its
base time. Hence the selected sink plaquettes cannot agree in either
of these two pairings. Exact center integration gives

\[
\boxed{
\langle(\widehat s_i+\widehat\tau_i)\widehat\tau_j
 \rangle_{\mathrm{Haar}}=0,
\qquad
\langle(\widehat s_i+\widehat\tau_i)\widehat c_j
 \rangle_{\mathrm{Haar}}=0,
\qquad i,j\in\{1,2\}.}
\tag{8}
\]

These are exact full-lattice **unweighted Haar bilinear** identities
for every original admissible `N` and mass, with the complete signed
Pfaffian families. They are not statements about the interacting
Wilson gauge weight. In particular that weight is not invariant under
independent link center signs; its plaquette character terms can supply
the missing boundaries. Equation (8) cannot orient the physical mixed
center or imply a vanishing physical Ward numerator.

Substituting (8) in (7) yields the following complete answer using only
the thirteen requested bilinears:

\[
\begin{aligned}
\mathcal K^{\mathrm{Haar,paired}}_{11}
={}&\frac12\mathcal K^{\mathrm{Haar}}_{11}
+\langle\widehat\tau_1\widehat\tau_2\rangle_{\mathrm{Haar}}^2
-\langle\widehat\tau_1^2\rangle_{\mathrm{Haar}}
 \langle\widehat\tau_2^2\rangle_{\mathrm{Haar}},\\
\mathcal K^{\mathrm{Haar,paired}}_{22}
={}&\frac12\left[
\mathcal K^{\mathrm{Haar}}_{22}
+\langle\widehat s_2\widehat c_1\rangle_{\mathrm{Haar}}^2
+\langle\widehat s_1\widehat c_2\rangle_{\mathrm{Haar}}^2
-2\langle\widehat s_1\widehat c_1\rangle_{\mathrm{Haar}}
   \langle\widehat s_2\widehat c_2\rangle_{\mathrm{Haar}}
\right],\\
\mathcal K^{\mathrm{Haar,paired}}_{12}={}&0.
\end{aligned}
\tag{9}
\]

The last line is the cancellation of two fully signed expressions.
Indeed the exchange contribution in (7) equals
`-K^(Haar)_12` after (8); the original unpaired off-diagonal need not
vanish. It is not bounded by zero or discarded. Positivity of the
diagonal forms in (9) follows from their exact integral representation
(6), and supplies no sign for either physical output.

The first line of (9) is at most `K^(Haar)_11/2`, since the two-by-two
Haar Gram of `tau_1,tau_2` has nonnegative determinant. Thus the complete
paired numerator squared norm is at most one half of the original
unpaired numerator squared norm. This is a rigorous norm statement
even when either norm is zero. A strict reduction or a numerical size
relative to the actual `(Z_N c_2)^4` has not been established.

The center argument also survives arbitrary mass differentiation of
the complete families: the mass insertions are center invariant.
For a Ward calculation the full breaking insertion and its cubic,
gauge, source and normalization contacts remain in their original
polynomial; (8) is not used to remove a term of that insertion.

## 5. Verification and scope

`verify_pointwise_reality_and_history_pairing.py` independently checks the
full four-spinor identities, both readout matrices, every Clifford
curvature plane, the full spatial and temporal Wilson hopping blocks,
the mass insertion and point-split source bilinear. Its tensor checks
retain all four spinor outputs and all three adjoint colors.

The first exact Haar fixture in that script is explicitly an **auxiliary
polynomial check** of equations (5)–(7). It evaluates all twenty-one
bilinears by rational unit-quaternion moments and independently evaluates
the paired two-history kernels as eight-variable polynomials. It is not
a Wilson lattice, not a physical Pfaffian family, and not endpoint
evidence. It verifies the signed off-diagonal and the reduction of the
error matrix without inferring a physical sign. A separate exact
center-charge fixture checks the eight cancellations (8), the
thirteen-entry closure (9), and a nonzero original off-diagonal whose
paired counterpart is exactly zero. The original lattice source-support
argument above supplies the all-`N` proof; the fixtures are not its
replacement.

For that auxiliary center-charge fixture the complete rational results
are

\[
\mathcal K^{\mathrm{Haar}}=
\begin{pmatrix}55/12288&1/6144\\1/6144&1187/49152\end{pmatrix},
\qquad
\mathcal K^{\mathrm{Haar,paired}}=
\begin{pmatrix}125/73728&0\\0&679/49152\end{pmatrix}.
\tag{10}
\]

The nonzero original `1/6144` cancels with the exchange contribution
`-1/6144` before division by two. These numbers belong only to the
declared auxiliary fixture.

The full original polynomial keeps the singular-chart Pfaffian, all
source contacts, the original separated probe, thermal arcs and
`beta_N=4 log N`. Neither (3) nor (5) evaluates its remaining interacting
gauge integral. The actual paired Gram's diagonal values and their size
relative to the original current, a physical signed center and a
same-mass determinant margin remain uncomputed. There is no admissible
mass sequence, no uniform small-ratio estimate and no completion
increment from this packet.
