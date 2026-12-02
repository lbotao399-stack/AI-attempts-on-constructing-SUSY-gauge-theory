# Complex and weighted magnetic contraction at the opposite cut

2 December 2026. Task cliff40-16, Issue 150, original Wilson–Majorana
B08.3.3. Human operator: Li Botao. Author: OpenAI ChatGPT,
GPT-6 Astra Pro, `/root/transverse_bound`.
The bound-size diagnostic (18a) was contributed by
`/root/transverse_identity` and independently checked by the coordinator;
that contribution is not part of its author's independent review.

**New results.** The concurrent [real-contraction theorem][contraction]
already proves the complete scalar CAR square, its constant `16`,
the spatial contact comparisons and the weighted operator endpoints.
Those results are inherited here, not claimed again. The present
extensions compute the exact weighted occupation spectrum and all its
Fock multiplicities, prove the sharp full-complex upper bound and its
possible zero sector, and derive a specified-cut current-relative
form ratio using the inherited complete electric coercivity.

At any stated admissible cut, the new complete contraction and the
inherited complete electric-middle coercivity give an actual
current-normalized outer-cut ratio tending to zero under its explicit
denominator condition. The electric middle in that ratio has no
`1/beta` prefactor. Restoring the original electric-current prefactor
multiplies the ratio bound by `beta^2`. No identity with the internal
heavy residual, original interacting sign, or score increase is asserted.

## 1. Complete source, frame and normalization

The original magnetic primitive and its complete two-step mark are
\[
 \widehat{\chi^B}_\kappa
 =\sum_{x,j}\gamma(F^{B,j}(x))\widehat\lambda_\kappa^j(x),
 \qquad
 T_{\chi^B}^{(2)}=T\widehat{\chi^B}_\kappa T .
 \tag{1}
\]
This is the source of [the magnetic residual theorem][magnetic], equation
(1). The superscript \(j\) is the inherited adjoint color label. The
full output spinor index remains open until its norm is summed.

The [original current definition][current] fixes
\[
 T_j=-i\sigma_j/2,\qquad
 F_{ij}=\frac18\sum_{p\in\mathrm{clover}_{ij}}(U_p-U_p^\dagger),
 \qquad
 \gamma(F^B)=\sum_{i<j}\gamma_i\gamma_j F_{ij}.
 \tag{2}
\]
Thus all four leaves and both orientations are retained. In the
one-particle quadratic forms below, \(F_{ij}\) denotes its complete
real adjoint coefficient vector over spatial sites and color.
The inner product is the original Euclidean inner product on that
whole real site-color space. In particular
\[
 \|F_{ij}(x)\|_{\mathrm{adj}}^2
 =2\operatorname{tr}_{\mathbf2}
       (F_{ij}(x)^\dagger F_{ij}(x))
 =4\left[\frac12\operatorname{tr}_{\mathbf2}
       (F_{ij}(x)^\dagger F_{ij}(x))\right].
 \tag{3}
\]
The first expression in (3) is the squared norm of the entire adjoint
coefficient vector. No spinor expansion is being used.

The complete canonical factor of [the connection theorem][connection]
is
\[
 F_m^{\rm can}=LL^\dagger,\qquad
 L=e^{-c^TA_{\rm can}c/2}(\det B_m)^{1/2}\Gamma(B_m^{-1/2}),
 \qquad
 B_m=(1+m)I+W_s .
 \tag{4}
\]
The matrix \(B_m\) is real symmetric on site-color coordinates and is
the identity on canonical spin. At the prescribed mass,
\[
 m=-\frac12,\qquad
 \frac12 I\preceq B_m\preceq\frac{13}{2}I.
 \tag{5}
\]
The full unitary \((F_m^{\rm can})^{-1/2}L\) turns the normalized
annihilation row into \(B_m^{-1/2}c\); its creator order is its adjoint.
This uses the entire canonical Gaussian, including its pairing
exponential. The scalar Wilson weight does not alter this equality.

When using this frame on a thermal column, conjugate the complete
transfer, both arcs and every source by that same gauge-dependent
unitary. It is not commuted through an original arc. Below the primitive
in (1) is understood in this full canonical frame; conjugating the
entire statements back gives the same physical forms.

## 2. Inherited complete scalar square and its exact normalization

The concurrent [real-contraction theorem][contraction], equations
(6)–(7), proves
\[
\boxed{
 (\widehat{\chi^B}_\kappa)^\dagger\widehat{\chi^B}_\kappa
 =
 2\sum_{i<j}\langle F_{ij},B_m^{-1}F_{ij}\rangle\,I_{\rm Fock}.}
 \tag{6}
\]
The product on the left contracts all four output spinor positions.
It is an equality of multiplication operators at each complete
spatial gauge configuration.

Its complete creator/annihilator calculation retains the original
real curvature, every off-diagonal site-color entry of \(B_m^{-1}\),
and every Fock occupation. The present exact replay independently
checks that inherited identity before testing the new extensions.

Equation (5) and the exact normalization (3) imply
\[
\boxed{\begin{split}
 \frac{16}{13}\sum_{x,i<j}
       \frac12\operatorname{tr}_{\mathbf2}(F_{ij}^\dagger F_{ij})\,I
 &\preceq
 (\widehat{\chi^B}_\kappa)^\dagger\widehat{\chi^B}_\kappa\\
 &\preceq
 16\sum_{x,i<j}
       \frac12\operatorname{tr}_{\mathbf2}(F_{ij}^\dagger F_{ij})\,I .
\end{split}}
\tag{7}
\]
The same calculation applies to the original local magnetic primitive,
with its curvature coefficient vectors based at one specified site;
\(B_m^{-1/2}c\) still contains all original fermion modes. It also
applies to a complete real spatially transported curvature or its real
spatial difference. For the global source the right side is extensive
in spatial volume; no spatial triangle inequality produces \(N^6\).

## 3. The original output Ward weight retains a full occupation term

Freeze \(G_+\) and \(\partial_0^c c_1\) at the original Ward clock
\(t=N/3\), with \(G_+>|\partial_0^c c_1|\). The exact weighted square is
\[
\begin{split}
&(\widehat{\chi^B}_\kappa)^\dagger
 [G_+I+(\partial_0^c c_1)\gamma_0]\widehat{\chi^B}_\kappa\\
&\quad=
 2G_+\sum_{i<j}\langle F_{ij},B_m^{-1}F_{ij}\rangle I
 +(\partial_0^c c_1)
   (\widehat{\chi^B}_\kappa)^\dagger
      \gamma_0\widehat{\chi^B}_\kappa .
\end{split}
\tag{8}
\]
The second full-Fock operator in (8) is generally nonzero. If the
displayed curvature quadratic form is positive, its spectrum is exactly
\[
 \left\{
 2\sum_{i<j}\langle F_{ij},B_m^{-1}F_{ij}\rangle,\quad
 0,\quad
 -2\sum_{i<j}\langle F_{ij},B_m^{-1}F_{ij}\rangle
 \right\}.
 \tag{9}
\]
The multiplicities are respectively
\(2^{6N^3-2},2^{6N^3-1},2^{6N^3-2}\).
Every complementary canonical occupation remains.

For completeness, the product of the annihilation coefficient with its
adjoint is the displayed curvature quadratic form times the full
two-spin identity. Its two nonzero singular values are equal. The
number operator of those two orthogonal canonical combinations has
occupations zero, one and two; all other canonical occupations give the
multiplicities above. The complementary creator order reverses the
number term. This proves (9) using a complete unitary canonical change
of basis, with no deleted modes. The canonical vacuum and completely
occupied state attain the two extremes. If the curvature quadratic form
is zero, the entire primitive is zero instead.

Consequently (8) has exactly the three spectral values
\[
\boxed{
 2\sum_{i<j}\langle F_{ij},B_m^{-1}F_{ij}\rangle
 \left\{G_++\partial_0^c c_1,\quad
        G_+,\quad
        G_+-\partial_0^c c_1\right\}.}
 \tag{10}
\]
In particular its upper bound is the same real-curvature upper bound
(7), multiplied by \(G_++|\partial_0^c c_1|\).
Equation (6) cannot simply be multiplied by \(G_+\) when the original
reader slope is nonzero. Refitting one scalar null coefficient changes
a complete vector; it does not delete the occupation operator in (8).
A proposed cancellation must prove its actual pairing with the
oppositely transported reader.

## 4. Full complex curvature combinations

A null subtraction can have a nonreal coefficient. Distinguish two
operations. Applying the fixed real primitive (1) to any complex input
column still satisfies (6) exactly. Replacing its real curvature by a
general complex combination of real curvature sources changes the
operator itself.

For that latter operation the valid complete bound is
\[
\boxed{
 0\preceq
 (\widehat{\chi^B}_\kappa)^\dagger\widehat{\chi^B}_\kappa
 \preceq
 4\sum_{i<j}\langle F_{ij},B_m^{-1}F_{ij}\rangle I
 \preceq
 32\sum_{x,i<j}\frac12\operatorname{tr}_{\mathbf2}
          (F_{ij}^\dagger F_{ij})I .}
 \tag{11}
\]
Here the quadratic form is the Hermitian site-color form for the complex
coefficients. For each coherent order the full CAR row bounds its
number form by its complete scalar coefficient trace. Each trace is
twice the sum in (11). Adding the two orders gives the factor four.
A common overall complex phase of a real curvature source still has
the stronger equality (6).

There is no uniform positive counterpart of the lower bound (7) for
arbitrary complex coefficients on every full-Fock input. The exact
verifier retains all six canonical modes and all 64 states in a
two-magnetic-plane example with relative coefficient \(i\). Its
complete square has zero and upper-endpoint eigenvalues, while its
curvature coefficient norm is nonzero. This is an algebra check on a
complex source, not a complexification of the physical gauge field or
a restriction of the original field integral.

## 5. Actual current-normalized forms at the chosen cut

Let \(s\) be an integer source clock with \(4\le s\le N-4\).
Use any nonzero complete four-reader source \(\Phi\), including a source
whose field-independent complex null coefficient was fitted at this
cut. Keep its original propagated column
\[
 T^{(s-2)/2}T_\Phi T^{(N-s-2)/2}.
 \tag{12}
\]
The original positive Ward weight may be incorporated into \(\Phi\)
by its positive square root, frozen at \(t=N/3\). This remains inside
the original four-reader source plane. Its own column norm is the
normalization throughout this section.

The complete four-reader inverse moments of [the reader theorem][readers],
Section 3, and the tilted-energy argument of [the source-plane theorem][plane],
Section 6, give, without requiring reflection invariance of \(\Phi\),
the sum of its two energy moments at (12) bounded by
\[
 \frac{N-4}{\min\{s-2,N-s-2\}}\,
 N^3(2640+80\log\beta).
 \tag{13}
\]
Indeed the complete tilted exponent is at least
\(\min\{s-2,N-s-2\}\) times the sum of the two nonnegative energies.
Its mean under exponential tilting cannot exceed its unpropagated
mean. Both original inverse moments are retained.

Apply the original logarithmic potential form [moments], equation
(18), to (12). Translation and cubic covariance of the entire
four-reader family give the same bound at each spatial plaquette.
At \(\beta=4\log N\), use the inherited symbol \(\epsilon\) for
\[
\epsilon=
\frac{
 \dfrac{N-4}{\min\{s-2,N-s-2\}}
      [2640+80\log(4\log N)]
 +\dfrac{39}{2}+6\log(13/2)+3\log1536
 +\dfrac92\log(4\log N)
}{12\log N}.
\tag{14}
\]
The actual mean plaquette deficit is also at most two. The exact
four-leaf clover estimate of [the curvature theorem][curvature],
equation (8b), then bounds its complete auxiliary square by
\(\epsilon(2-\epsilon)\) when \(\epsilon\le1\), and by one otherwise.

Apply the real-curvature operator (7) to every Hilbert–Schmidt column
of (12), retaining both its original input-source rows and all four
new output rows of the primitive. Division by the same full column
norm gives
\[
\boxed{
 \frac{\text{complete added magnetic-primitive squared form at }s}
      {\text{unchanged full squared column norm at }s}
 \le
 \begin{cases}
 48N^3\epsilon(2-\epsilon),&0\le\epsilon\le1,\\
 48N^3,&\epsilon\ge1 .
 \end{cases}}
 \tag{15}
\]
The local primitive has \(48\) in place of \(48N^3\).
The inherited complete CAR identity makes this a bound after the actual
color–fermion contraction, rather than an auxiliary trace assertion.
If the original frozen Ward weight acts on the input-source rows,
it is already included in (12), and no condition-number cost arises.
If it acts on the new contracted output, equation (10) must instead
be used with its explicit slope dependence.

The distinction between those two weight placements is essential.
There are two retained spinor-output factors in the added form (15).
The original internal heavy residual has its own single four-output
source. Equation (15) does not identify those different marked
operators. In particular the magnetic primitive reverses fermion
parity; multiplying an already odd current column is an additional
operation, not a replacement formula for the original odd residual.

## 6. Comparison with the full electric middle at that same cut

The [complete electric coercivity theorem][electric], equations
(2), (38) and (40), applies to precisely the same smooth physical
columns after the full canonical frame change. It keeps its creator
derivative, all variable CAR coefficients and the entire cubic
connection. The normalized complete electric-middle squared form is
at least
\[
 \left[
 \frac{27}{416}\frac{(1-\epsilon)^2}{\epsilon}-2^{96}
 \right]N^3 ,
 \qquad 0<\epsilon<1 .
 \tag{16}
\]
Using an upper bound \(\epsilon\) is valid here because
\((1-\epsilon)^2/\epsilon\) decreases on \((0,1)\).
The underlying uncertainty argument is unchanged by the admissible
clock or by the field-independent four-reader coefficients.

Whenever the denominator below is positive, (15)–(16) give the actual
outer-cut form ratio
\[
\boxed{
 \frac{\text{complete added magnetic-primitive squared form}}
      {\text{complete added electric-middle squared form}}
 \le
 \frac{48\epsilon(2-\epsilon)}
 {\dfrac{27}{416}\dfrac{(1-\epsilon)^2}{\epsilon}-2^{96}} .}
 \tag{17}
\]
The same original propagated column and full signed-law normalization
occur in numerator and denominator. No coefficient-space Gram floor or
absolute-to-current normalization division is used.

For any family of admissible cuts with
\(\min\{s-2,N-s-2\}\) bounded below by a fixed positive multiple of \(N\),
the explicit (14) tends to zero. The denominator condition then holds
eventually and the right side of (17) tends to zero.
No finite-prefix assertion is inferred from that limit.

The original electric primitive is the full middle divided by
\(\beta\), as fixed by [electric], Section 1. Therefore comparison
against that physical electric primitive has exactly
\[
 \frac{48\beta^2\epsilon(2-\epsilon)}
 {\dfrac{27}{416}\dfrac{(1-\epsilon)^2}{\epsilon}-2^{96}}
 \tag{18}
\]
in place of the right side of (17).
Omitting \(\beta^2\) would change the original source normalization.
There is an exact quantitative diagnosis of this particular upper
certificate. Equation (14) gives
\(\epsilon\ge3\log\beta/(2\beta)\). If the denominator of (18)
is positive, it is strictly below \(27/(416\epsilon)\), and
\(2-\epsilon>1\). Hence
\[
\boxed{
 \text{right side of (18)}
 >\frac{6656}{9}\beta^2\epsilon^2
 \ge1664(\log\beta)^2>1664,
 \qquad \beta=4\log N,\quad N\ge36.}
 \tag{18a}
\]
The last strict inequality uses \(\beta>4>e\).
Thus this explicit upper certificate does not prove physical
smallness at any required cutoff. Equation (18a) is not a lower
bound on the actual physical ratio. A full residual estimate can
still use the original coherent cancellations that are absent from
this separate positive-form comparison.

## 7. Opposite-cut refitting and the remaining placement

The immutable [opposite-cut donor][opposite] preserves the original
Ward pairing by oppositely transporting its reader and residual and
fitting the residual's null coefficient at that opposite cut.
The coefficient is field independent; the original Ward matrix is
frozen. Equations (13)–(18) apply to a complete four-reader column at
the stated opposite cut whenever that is the column actually present.

These estimates do not improve the prefactor in (14) when the shorter
arc is shortened. They also do not identify the full magnetic
commutator kernel
\[
 (2\kappa)^{-6N^3}M_g(U)K(U,V)
 [\gamma(F^B(V))-\gamma(F^B(U))]M_g(V)
 \tag{19}
\]
with a magnetic multiplication operator on (12).
The two adjacent density factors in (19) are retained. Applying (6)
between them would require moving the left density through a
fermion row, which is not part of this theorem.

Likewise the complete electric force and rooted spatial terms retain
their ordered density derivatives and cubic contacts. A scalar
refitting does not remove them. To move a subtraction through a
proposed contraction, its adjoint must send the corresponding reader
to a vector orthogonal to the unchanged null column; that is an
additional exact condition. Auxiliary tracelessness alone does not
supply it.

Thus the new spectrum (10), complex bound (11), and specified-cut
forms (15), (17) extend the inherited real identity (6).
The complete opposite-cut residual,
the unchanged original reader pairing, and its required strict
smallness at \(\beta=4\log N\) remain to be connected by an actual
ordered source comparison. No negative Ward numerator or new
scoring criterion is established here.

## 8. Exact replay

Run with Python and SymPy:
\[
 \texttt{python3 -I -B verify\_complete\_magnetic\_contraction.py}
\]
with `--source-cache` pointing to the complete immutable files in
`complete_magnetic_contraction_sources.json`, and optional
`--output complete_magnetic_contraction_receipt.json`.

The checker uses the entire 64-state Fock space of six canonical modes,
the native four-spin Clifford matrices and both complete coherent
orders. It checks dense noncommuting real color metrics, all three
magnetic planes, exact four-leaf SU(2) curvature normalization,
the full scalar square, the retained weighted occupation spectrum,
and the complex-source upper bound and zero sector.
A nonzero Gaussian pairing factor is retained when checking the
canonical normalized rows. These are finite exact algebra checks,
not a physical gauge integral or a restriction of the theorem's
original Fock space. All-volume and original-cut statements are
proved by the full operator identities and source estimates above.

[connection]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b598450bd1cd74a22597e4b5b17528f2383b9962/n1/research/november_b08_ward_sign_20261202/current_normalized_heavy_halo/connection/canonical_electric_metric_connection.md
[current]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7e9f165bab5eae628409d158ba6c9ec9f38cc2ce/n1/research/stage30_20261124/wilson/ward/current_and_ward.md
[density]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b598450bd1cd74a22597e4b5b17528f2383b9962/n1/research/november_b08_ward_sign_20261202/complete_density_transfer_identity.md
[magnetic]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b598450bd1cd74a22597e4b5b17528f2383b9962/n1/research/november_b08_ward_sign_20261202/initial_transverse_clock/original_clock_magnetic_residual.md
[curvature]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b598450bd1cd74a22597e4b5b17528f2383b9962/n1/research/november_b08_ward_sign_20261202/null_reader_20261202/same_cut_transverse_curvature.md
[electric]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b598450bd1cd74a22597e4b5b17528f2383b9962/n1/research/november_b08_ward_sign_20261202/complete_electric_outer_cut_coercivity.md
[plane]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b598450bd1cd74a22597e4b5b17528f2383b9962/n1/research/november_b08_ward_sign_20261202/negative_mass_source_plane_coercivity.md
[moments]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b598450bd1cd74a22597e4b5b17528f2383b9962/n1/research/november_b08_ward_sign_20261202/negative_mass_actual_current_moments.md
[opposite]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7173d3e10f20a3a8eb6522084cb1901fc5aaf7cb/n1/research/openai_november_reproduction_20261201/ward_mass/WARD_OPPOSITE_CUT_QUOTIENT.md
[contraction]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/36a8350b928c93aa84a1be1c319dff7405d2d341/n1/research/november_b08_ward_sign_20261202/transport_leakage_20261202/original_color_fermion_contraction.md
[readers]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b598450bd1cd74a22597e4b5b17528f2383b9962/n1/research/november_b08_ward_sign_20261202/gram_changed_source_20261202/reader_closed_current_gram.md
