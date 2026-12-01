# Simultaneous spatial tilt with the complete Wilson trace

1 December 2026. Human operator: Li Botao. Authors: ChatGPT,
GPT-6 Astra Pro; complete Wilson trace input by `/root`, simultaneous
spatial tilt and composition by `/root/chiral_transfer`. Independent
reviews are separate. This is an original-law estimate, with no claimed
completion or score increase.

The prior full-cap spatial pressure constant is `48`; the prior
inverse-coupling magnetic derivative estimate and full source identity
are already proved. The new constants below are `102/5` for the spatial
pressure and `2108/25` for the derivative. The inverse-coupling scaling
itself is inherited. The exact overlap and source pins are recorded in
`spatial_tilt_sources.json`.

## 1. Original domain and the complete operator trace

Keep the original compact Wilson–Majorana theory, normalized Haar and
Berezin measures, periodic gauge links and spatial spinors, and the
original antiperiodic temporal seam. In the existing notation,

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad
|m|\le1/2592,\quad V=N^4,\quad
\beta_N=4\log N,\quad g_N^2=1/\log N.
\tag{1}
\]

The full canonical Wilson operator is [current and Ward source, (2)]
[ward]. Its shifts carry the actual adjoint links and temporal seam:

\[
D_W(m)=m+4-\frac12\sum_{\mu=0}^3
\bigl[(1-\gamma_\mu)T_\mu+(1+\gamma_\mu)T_\mu^\dagger\bigr].
\tag{2}
\]

One half of each bracketed directional pair in (2) is unitary: the shift commutes
with its spin matrix, \(\gamma_\mu^\dagger=\gamma_\mu\),
\(\gamma_\mu^2=I\), and multiplying the complete two terms gives
the identity. For sides at least three, a single shift, a double shift
in one direction, and a shift in each of two different directions have
no diagonal site entries. Hence their full traces vanish. The seam
changes entries, but never this absence of diagonal entries. Expanding
the complete product in (2), taking its trace over all `12V` original
spinor, adjoint-color and site variables, therefore gives exactly

\[
\boxed{
\operatorname{Tr}\bigl(D_W(m)^\dagger D_W(m)\bigr)
=12V\bigl[(m+4)^2+4\bigr].}
\tag{3}
\]

For the complete oriented Pfaffian, its fourth absolute power is
\(\det(D_W^\dagger D_W)\). The arithmetic–geometric mean inequality
on all `12V` eigenvalues of this positive matrix, including any zeros,
then proves

\[
\boxed{
\left|\frac{\operatorname{Pf}(CD_W(m))}{\operatorname{Pf}C}\right|
\le\bigl[(m+4)^2+4\bigr]^{3V}.}
\tag{4}
\]

No field space, spinor output, singular background or occupation degree
is removed in (2)–(4).

## 2. One full partition comparison for a simultaneous spatial tilt

Use the existing potential-centered positive transfer
\(T=(vF_m^{\rm can})^{1/2}K(vF_m^{\rm can})^{1/2}\), where
\(v=\exp[-\beta_N\sum_{p\ {\rm spatial}}(1-\operatorname{tr}U_p/2)]\).
Its physical normalization is the ordinary antiperiodic trace
\(Z_N=\operatorname{Tr}_{\rm physical}T^N>0\). A nonnegative scalar
function of one full spatial slice has a nonnegative expectation in
this trace. This assertion does not make the joint spacetime
Pfaffian integrand positive. [Full source transfer, §5][transfer]

The complete Fock mass-order theorem [mass, (4)–(7)][mass] gives

\[
Z_{N,m}\ge(1+m)^{6V}Z_{\rm gauge}.
\tag{5}
\]

Its proof compares the complete densities at two masses, uses min–max
for the complete positive transfers, and takes the leading coefficient
of the entire Pfaffian polynomial as the second mass tends to infinity.
The same argument applies after multiplication of the spatial weight
by any positive bounded, mass-independent slice factor. In particular,
it applies with all three spatial plaquette coefficients equal to
\(\beta_N/4\), while the temporal coefficient remains \(\beta_N\).

For the existing positive multiplier notation `f`, take the full scalar
multiplier

\[
f=\exp\left[\frac{3\beta_N}{4}
\sum_{p\ {\rm spatial}}\left(1-\frac{\operatorname{tr}U_p}{2}\right)
\right].
\tag{6}
\]

The sum contains all `3N^3` spatial plaquettes of one original slice.
Schatten Hölder on the same physical Hilbert space gives

\[
\begin{aligned}
\operatorname{Tr}(fT^N)
&=\operatorname{Tr}\bigl[(T^{1/2}fT^{1/2})T^{N-1}\bigr]\\
&\le\bigl[\operatorname{Tr}(T^{1/2}fT^{1/2})^N\bigr]^{1/N}
       (\operatorname{Tr}T^N)^{(N-1)/N},\\
\operatorname{Tr}(T^{1/2}fT^{1/2})^N
&=\operatorname{Tr}(f^{1/2}Tf^{1/2})^N.
\end{aligned}
\tag{7}
\]

The last transfer has exactly the stated spatial coupling
\(\beta_N/4\); the temporal convolution, full fermion density,
temporal seam and holonomy integrations are unchanged. Jensen's
inequality in the positive original slice marginal now proves

\[
\frac1{N^3}\left\langle\sum_{p\ {\rm spatial}}
\left(1-\frac{\operatorname{tr}U_p}{2}\right)\right\rangle_m
\le\frac4{3\beta_N V}
\log\frac{Z_{N,m;\,\mathrm{spatial\ coefficient}\ \beta_N/4}}
              {Z_{N,m}}.
\tag{8}
\]

All real slice tilts used here are finite bounded multipliers at each
regulator. No assertion that the multiplier commutes with the transfer
is used. Equation (8) is also the corresponding chord bound for the
convex spatial pressure proved by Schatten interpolation in
[the signed pressure source, §1][pressure].

## 3. Six pure-gauge half-coupling comparisons

The complete SU(2) Wilson convolution eigenvalues in the source's
existing notation are

\[
\lambda_\ell(\beta)=\frac{2e^{-\beta}}\beta I_{\ell+1}(\beta),
\qquad
\lambda_\ell(\beta/2)\le2^{3/2}\lambda_\ell(\beta),
\quad\ell=0,1,\ldots .
\tag{9}
\]

These are the full convolution eigenvalues, with no truncation. The
half-coupling inequality is proved in [the signed pressure source,
§3][pressure]: the ratio is maximal at \(\ell=0\), and the complete
Haar radial integral at \(\ell=0\) gives the factor \(2^{3/2}\).

In the pure-gauge comparison only, quantize along an axis of the
spatial plane whose coefficient is being changed. One halving changes
exactly `N^3` kinetic link factors at each transfer step. Every other
positive anisotropic coefficient is held fixed, so the spatial
multiplier is identical on the two sides. Complete operator order,
congruence and min–max give the partition factor \(2^{3V/2}\).
Perform two halvings in each of the three spatial planes. Consequently

\[
\frac{Z_{\rm gauge;\,\mathrm{spatial\ coefficient}\ \beta_N/4}}
     {Z_{\rm gauge}}
\le (2^{3V/2})^6=2^{9V}.
\tag{10}
\]

All intermediate coefficients remain positive. Each rotation in this
argument concerns only a pure-gauge comparison integral. The actual
Majorana transfer is always quantized in its original temporal
direction, with its original antiperiodic seam.

Apply the complete Pfaffian upper bound (4) to the tilted partition
and the complete lower comparison (5) to the original denominator.
Together with (10), this gives

\[
\frac{Z_{N,m;\,\mathrm{spatial\ coefficient}\ \beta_N/4}}
     {Z_{N,m}}
\le
\left[\frac{(m+4)^2+4}{(1+m)^2}\right]^{3V}2^{9V}.
\tag{11}
\]

The fermion comparison is paid once in (11), after the three
pure-gauge plane comparisons have been composed. This is the
improvement over applying separate pressure comparisons to each
individual spatial plaquette orientation.

## 4. Exact mass-cap constants

Equations (8)–(11) prove the mass-specific original-law estimate

\[
\boxed{\begin{aligned}
\frac1{N^3}\left\langle\sum_{p\ {\rm spatial}}
\left(1-\frac{\operatorname{tr}U_p}{2}\right)\right\rangle_m
\le\frac4{3\beta_N}\left[
3\log\frac{(m+4)^2+4}{(1+m)^2}+9\log2\right].
\end{aligned}}
\tag{12}
\]

The rational function inside the logarithm has derivative
\(-2(3m+16)/(1+m)^3<0\) for \(m>-1\). Its maximum on the entire
original mass cap is therefore exactly

\[
\frac{(4-1/2592)^2+4}{(1-1/2592)^2}
=\frac{134348545}{6713281}.
\tag{13}
\]

The following finite rational inequalities certify the logarithmic
bounds; every omitted term of each exponential series is positive:

\[
\sum_{k=0}^{16}\frac{3^k}{k!}>
\frac{134348545}{6713281},\qquad
\sum_{k=0}^{4}\frac{(7/10)^k}{k!}>2.
\tag{14}
\]

Thus the bracket in (12) is strictly less than
\(9+63/10=153/10\). The resulting uniform bound is

\[
\boxed{
\frac1{N^3}\left\langle\sum_{p\ {\rm spatial}}
\left(1-\frac{\operatorname{tr}U_p}{2}\right)\right\rangle_m
<\frac{102}{5\beta_N}<\frac{21}{\beta_N}.}
\tag{15}
\]

The prior bound is \(48/\beta_N\), at the exact pin
[recorded in the earlier thermal magnetic proof, (20)][prior].
Equation (15) improves its constant by the factor \(17/40\).
It neither introduces a new law nor proves a new inverse-coupling
scaling exponent.

## 5. The complete magnetic source and both thermal arcs

The anti-Hermitian original clover is
\(F_{ij}(x)=\sum_{p\in\operatorname{clover}_{ij}(x)}
(U_p-U_p^\dagger)/8\), with four full matrices. The source convention
is \(\operatorname{tr}(T_cT_d)=-\delta_{cd}/2\); hence its color
norm is \(2\operatorname{tr}(F_{ij}^\dagger F_{ij})\). The inherited
complete four-leaf matrix inequality and multiplicity count give

\[
2\sum_{x,\,i<j}\operatorname{tr}(F_{ij}(x)^\dagger F_{ij}(x))
\le8\sum_{p\ {\rm spatial}}
\left(1-\frac{\operatorname{tr}U_p}{2}\right).
\tag{16}
\]

The hats retain the original full canonical insertion map. Its exact
four-spinor identity is [prior, (21)–(23)][prior]

\[
\begin{aligned}
\sum_a\left(\widehat{\sum_x\chi_a^B(x)}\right)^\dagger
             \widehat{\sum_x\chi_a^B(x)}
&=\sum_a\widehat{\sum_x\chi_a^B(x)}
        \left(\widehat{\sum_x\chi_a^B(x)}\right)^\dagger\\
&=2\sum_{1\le i<j\le3}\langle F_{ij},B_m^{-1}F_{ij}\rangle I\\
&\preceq\frac{16}{1+m}\sum_{p\ {\rm spatial}}
       \left(1-\frac{\operatorname{tr}U_p}{2}\right)I.
\end{aligned}
\tag{17}
\]

Here the inner product contains the entire spatial-color matrix
\(B_m^{-1}\), including all off-diagonal entries. The spatial sum
is inside each full magnetic source before squaring; all four spinor
outputs in the inherited sum over `a` remain. The last line uses
\(B_m\succeq(1+m)I\) and (16). This is an operator identity for
the single-source images, not a replacement of a coincident
Grassmann product by a product of its images.

Taking the original positive slice expectation of (17), using (15),
improves its complete thermal row budget to

\[
\frac1{N^3}\left\langle
\sum_a\left(\widehat{\sum_x\chi_a^B(x)}\right)^\dagger
             \widehat{\sum_x\chi_a^B(x)}\right\rangle_m
<\frac{1632}{5(1+m)\beta_N}.
\tag{18}
\]

For complete transfer states with \(\lambda_r>\lambda_s>0\),
the inherited scalar \(x=\lambda_s/\lambda_r\) gives the full
two-orientation derivative coefficient

\[
\frac12(\lambda_r^N+\lambda_s^N)
\frac{x^{t-1}(1-x^2)(1-x^t)}{1+x^{3t}}.
\tag{19}
\]

The denominator retains the second thermal arc. Equal-eigenvalue
terms have their exact zero centered derivative. The complete
coherent adjoint makes the spin-summed vertex weights symmetric in
the two states. Therefore the weighted row sum with
\(\lambda_r^N+\lambda_s^N\) is bounded by the actual thermal
expectation in (18), times \(N^3Z_N\). All common momenta and all
states at those momenta remain. [Paired magnetic source, (3)–(6)]
[paired]

The sharper already proved scalar envelope is

\[
\max_{0\le x\le1}
\frac{x^{t-1}(1-x^2)(1-x^t)}{1+x^{3t}}
<\frac{31}{60t},\qquad t\ge12.
\tag{20}
\]

Its complete rational Bernstein certificate is inherited from
[paired, (11)–(13)][paired], rather than claimed as a new calculation.
Insert (18) into the full derivative sum and restore the exact
factor \(1/(2N^3Z_N)\). The constants multiply to
\((1632/5)(1/2)(31/60)=2108/25\). Consequently

\[
\boxed{\begin{aligned}
0<-\partial_0^c\langle\chi^B,\chi^B\rangle_t
&<\frac{31}{5(1+m)t}
    \min\left\{1,\frac{68}{5\beta_N}\right\}\\
&\le\frac{4097952}{64775\,N\log N}.
\end{aligned}}
\tag{21}
\]

The first branch retains the old fieldwise row cap
\(24N^3/(1+m)\). The second uses (18). Strict positivity is
the inherited complete magnetic derivative-Gram theorem. For
comparison with the earlier \(13/(25t)\) envelope, (15) also gives

\[
0<-\partial_0^c\langle\chi^B,\chi^B\rangle_t
<\frac1{25(1+m)t}
\min\left\{156,\frac{10608}{5\beta_N}\right\}
\le\frac1{25(1+m)t}
\min\left\{156,\frac{2184}{\beta_N}\right\}.
\tag{22}
\]

The improvement applies at every original admitted cutoff, including
the finite prefix. Indeed \(e<11/4\), and
\(11^7=19487171<1296\cdot4^7=21233664\). Hence
\(4\log36>14>68/5\), so the second branch in (21) is strictly
smaller than the old fieldwise branch throughout (1).

## 6. Exact scope of the advance

The proved change is an unconditional improvement of the original
unmarked one-slice spatial energy and complete separated magnetic
derivative constants, uniform over the whole original mass cap and
all required cutoffs. It retains the original full source, ordinary
antiperiodic trace, two thermal orientations and signed normalization.

It does not compare that magnetic derivative with the actual
propagated full-current norm \(G_+=-\partial_0^c c_2(t)\), give a
sign to the electric–magnetic cross contraction in \(P\), or bound
the Ward residual relative to its actual Wronskian. The physical
inverse-spacing factors of the curvature remain to be controlled.
B08.3.3, the critical trajectory, the continuum hierarchy and the
supersymmetry reconstruction remain open. Accepted-score change: zero.

[ward]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/85526eb1237315a51e674408f064023da3a32b7a/n1/research/stage30_20261124/wilson/ward/current_and_ward.md
[transfer]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b67367dc14f178fc21b122bad062671ed8113830/n1/research/stage25_20261124/source_transfer_theorem.md
[mass]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/85526eb1237315a51e674408f064023da3a32b7a/n1/research/stage45_curved_20261124/mass/wilson_mass_normalization.md
[pressure]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b67367dc14f178fc21b122bad062671ed8113830/n1/research/wilson_signed_magnetic_contact/README.md
[prior]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ec52621d5f3b68c565bc20562091d8332c18b6bb/n1/research/cliff40_20261126/15/b08_bv_physical_margin_20261201/conditional/complete_spatial_thermal_magnetic_bound.md
[paired]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ec52621d5f3b68c565bc20562091d8332c18b6bb/n1/research/cliff40_20261126/15/b08_magnetic_thermal_envelope_20261201/complete_paired_magnetic_bound.md
