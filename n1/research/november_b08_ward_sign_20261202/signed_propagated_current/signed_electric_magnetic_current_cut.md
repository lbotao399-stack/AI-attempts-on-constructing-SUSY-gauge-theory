# Signed electric–magnetic form on the propagated original current

2 December 2026. Task `cliff40-16`, Issue 150, Wilson–Majorana B08.3.3.
Human operator: Li Botao. Scientific input: PR292
`cd64048bb5eb0a85b91bf3d5ea5d71c5f403c55a`; instruction input: main
`496b64b7c802cf87e13431a8b22630ea45a352a2`.
Authors: OpenAI ChatGPT, GPT-6 Astra Pro, `/root` proposed testing the
signed full electric–magnetic anticommutator; `/root/signed_current_form`
derived the cancellation, complete coefficient bound, retained weighted
and separated-cut terms, and wrote the verifier. Distinct internal AI
review is recorded separately.

**Result.** At every original spatial gauge configuration, the Hermitian
part of the complete electric–magnetic differential product has no
first-order part in the identity spinor readout. Its complete remaining
multiplication operator has an explicit bound. Consequently the signed
form on each propagated original-current column obeys

\[
\boxed{
\left|\operatorname{Re}\sum_\alpha
 \langle\widehat{\chi^E}_\alpha\psi,
        \widehat{\chi^B}_\alpha\psi\rangle\right|
\le\frac{2^{32}N^3}{\beta}\|\psi\|^2.}
\tag{1}
\]

The electric middle in (1) includes its original `1/beta`. Every linear,
cubic, differentiated-creator and metric term remains. The same
cancellation does **not** remove the original `gamma_0` readout's
first-order term or the commutators created by a transfer between the
two middles. Both are calculated below. Thus (1) is a current-normalized
signed outer-cut supplier, not a bound for the odd heavy Ward residual
and not a score increment.

## 1. Original operators and source normalization

Keep `m=-1/2`, `beta=4 log N`, `3|N`, `N>=36`, and `t=N/3`.
The canonical factor and full coherent source are exactly those of
[the connection theorem][connection] and [the original color contraction][color]:

\[
\begin{aligned}
F_m^{\rm can}&=LL^\dagger,\qquad
\tfrac12I\preceq B_m\preceq\tfrac{13}2I,\\
L^{-1}F_m^{\rm can}[\lambda]L^{-\dagger}
&=\binom{\epsilon[(B_m^{-1/2}c)^\dagger]^T}{B_m^{-1/2}c}.
\end{aligned}
\tag{2}
\]

The transpose forms the creator spinor and leaves its operator order
unchanged. The full unitary change from the positive density frame
conjugates the complete transfer, every source and both arcs. The
physical trace, original signed partition and all four spinor outputs
remain fixed. The native frame is the consistent frame of
[the density theorem][density], equation (18), and
[the subsequent native-frame correction][frame].

The symbols `widehat(chi^E)` and `widehat(chi^B)` denote the complete
electric differential middle and magnetic multiplication middle in
this canonical frame. The former includes `1/beta`; the source marks
are obtained by the original neighboring transfer factors. The entire
electric expression before its factor `1/beta` is [connection], (6),
contracted with the unchanged `gamma_0 gamma_i` and all original site,
color and direction indices. Its principal coefficient for
`D_i^a(x)` is explicitly

\[
2\gamma_0\gamma_i
L^{-1}F_m^{\rm can}[\lambda^a(x)]L^{-\dagger}.
\tag{3}
\]

The difference between `beta widehat(chi^E)` and (3) times each
`D_i^a(x)`, summed in its displayed order, is a multiplication
operator. It contains the full creator-row derivative and the entire
canonical connection contribution. No term is discarded in making
this separation by differential order.

The November source `SourceRead.TaperHol.test`, lines 98–105, and
`Calibration.Transported`, lines 167–171, at the pinned
[Calibration.lean][calibration] retain the marked and unmarked
densities from the same history. Equation (1) is used below with the
same literal propagated-current norm; no reference partition or free
normalization is substituted.

## 2. Exact full-spinor cancellation

For each original `x,i,a`, the complete four-output contractions obey

\[
\begin{aligned}
(\widehat{\chi^B})^\dagger
 \left(2\gamma_0\gamma_iL^{-1}F_m^{\rm can}[\lambda^a(x)]L^{-\dagger}\right)
&=
 \left(2\gamma_0\gamma_iL^{-1}F_m^{\rm can}[\lambda^a(x)]L^{-\dagger}\right)^\dagger
 \widehat{\chi^B},\\
(\widehat{\chi^B})^\dagger\gamma_0
 \left(2\gamma_0\gamma_iL^{-1}F_m^{\rm can}[\lambda^a(x)]L^{-\dagger}\right)
&=-
 \left(2\gamma_0\gamma_iL^{-1}F_m^{\rm can}[\lambda^a(x)]L^{-\dagger}\right)^\dagger
 \gamma_0\widehat{\chi^B}.
\end{aligned}
\tag{4}
\]

The adjoints in (4) contract all four original output positions; they
are operators on the entire original Fock space. To verify (4), use
the full native Clifford products in (2). The electric product
interchanges the creator and annihilator positions while the
magnetic product preserves them. Consequently each product in (4)
contains the complete two-creator and two-annihilator terms. Their
reversal uses the original canonical anticommutation relations and
`epsilon sigma_i^T=-sigma_i epsilon`. All real off-diagonal entries of
`B_m^{-1/2}` and all real curvature coefficients remain. Reversing the
identity-readout product gives the same complete sum. Inserting
`gamma_0` changes the sign between its two coherent orders and gives
the second equality. No assumption about the state or its occupation
is used. In particular the second product need not vanish.

Haar integration by parts, `D_i^a(x)^dagger=-D_i^a(x)`, and the first
line of (4) give the following exact multiplication operator:

\[
\begin{aligned}
&\beta\big[(\widehat{\chi^E})^\dagger\widehat{\chi^B}
             +(\widehat{\chi^B})^\dagger\widehat{\chi^E}\big]\\
={}&-\sum_{x,i,a}D_i^a(x)
 \left[
 \left(2\gamma_0\gamma_iL^{-1}F_m^{\rm can}[\lambda^a(x)]L^{-\dagger}\right)^\dagger
 \widehat{\chi^B}\right]\\
&+\left[\beta\widehat{\chi^E}
 -\sum_{x,i,a}2\gamma_0\gamma_iL^{-1}F_m^{\rm can}[\lambda^a(x)]L^{-\dagger}D_i^a(x)
 \right]^\dagger\widehat{\chi^B}\\
&+(\widehat{\chi^B})^\dagger
 \left[\beta\widehat{\chi^E}
 -\sum_{x,i,a}2\gamma_0\gamma_iL^{-1}F_m^{\rm can}[\lambda^a(x)]L^{-\dagger}D_i^a(x)
 \right].
\end{aligned}
\tag{5}
\]

In the first line on the right, `D` differentiates only the entire
bracketed coefficient. The two last bracketed expressions are exactly
the multiplication remainder just described. Thus (5) retains every
derivative of the original metric and curvature, both coherent orders,
and the linear and cubic connection pieces.

## 3. Explicit pointwise bound for the whole right side

All estimates in this section are in the entire Fock operator norm at
an arbitrary original gauge configuration. The inherited complete
magnetic square is [color], (6)–(7):

\[
\sum_\alpha(\widehat{\chi^B}_\alpha)^\dagger
                     \widehat{\chi^B}_\alpha
\preceq48N^3I.
\tag{6}
\]

For one original derivative, [the electric coercivity theorem][electric],
(4)–(6), gives row bounds `35(12/13)^dist(x,y)` for the derivative of
`B_m^{-1/2}c`, and `sum_y(12/13)^dist(x,y)<=15625`.
Each curvature coefficient has absolute value at most two. Hence,
in one complete output row, differentiating the metric part of the
magnetic source costs at most

\[
3\cdot3\cdot2\cdot35\cdot15625=9843750.
\tag{7}
\]

The first factors count all three planes and colors. The full native
spatial Clifford planes have one entry of modulus one in each output
row. The estimate concerns the complete source sum, not a selected
component of the physical theory.

For the remaining curvature derivative, use exactly the four leaves
of [the original current definition][current], equation (4). One spatial bond belongs to
four elementary spatial plaquettes. Each appears in four original
based clovers. Thus either bond has sixteen leaf occurrences, and the
two-incident derivative has at most thirty-two occurrences. A single
leaf contributes `(U_p-U_p^dagger)/8`. Its derivative has fundamental
operator norm at most `1/8`, since the fundamental color generator has
norm `1/2`. Each of its three adjoint coefficients therefore has
absolute value at most `1/4`. The full coefficient sum of that
derivative is bounded by

\[
32\cdot3\cdot\tfrac14=24.
\tag{8}
\]

Each normalized row has norm at most `sqrt(2)<2`. The curvature part
of the derivative of one magnetic output therefore costs at most
forty-eight. Equations (7)–(8) give

\[
\|D_i^a(x)\widehat{\chi^B}_\alpha\|
\le9843798<2^{24},\qquad
\sum_\alpha(D_i^a(x)\widehat{\chi^B}_\alpha)^\dagger
                   D_i^a(x)\widehat{\chi^B}_\alpha
\preceq2^{50}I.
\tag{9}
\]

The product rule in the first term of (5) has two complete pieces.
For the first, the global principal-coefficient divergence square
is at most `2^52 N^3`: [electric], (13)–(15), supplies `2^50 N^3`
for both complete normalized-row divergences, and the principal
factor two in (3) costs four. Combining with (6) bounds this piece by

\[
2^{26}\sqrt{48}\,N^3<2^{29}N^3.
\tag{10}
\]

For the second, the full principal-coefficient square for one
`x,i,a` equals `8(B_m^{-1})_{xa,xa}I` and is at most sixteen.
There are `9N^3` original derivatives. Operator Cauchy–Schwarz with
(9) therefore bounds the entire second piece by

\[
\sqrt{(144N^3)(9\cdot2^{50}N^3)}
=36\cdot2^{25}N^3<2^{31}N^3.
\tag{11}
\]

Thus the entire differentiated coefficient in (5) has norm less
than `2^32 N^3`.

The remaining electric multiplication column consists of its
creator-row divergence, with squared column norm at most
`2^52 N^3`, and its complete connection column. The latter has
squared column norm at most `2^47 N^3` by [electric], (34).
Consequently the multiplication remainder has column norm bounded by

\[
(2^{26}+\sqrt{2^{47}})N^{3/2}<2^{27}N^{3/2}.
\tag{12}
\]

Both of its products with the complete magnetic column in (5)
together have norm less than

\[
2\cdot2^{27}\sqrt{48}\,N^3<2^{31}N^3.
\tag{13}
\]

Equations (10)–(13) prove the whole-operator estimate

\[
\left\|\beta\big[(\widehat{\chi^E})^\dagger\widehat{\chi^B}
             +(\widehat{\chi^B})^\dagger\widehat{\chi^E}\big]\right\|
<2^{33}N^3.
\tag{14}
\]

The left side means the bounded multiplication representative (5).
Taking its quadratic form and dividing by `2 beta` proves (1).
No electric kinetic norm, plaquette entropy or absolute electric
norm enters (14).

## 4. Literal propagated-current normalization and opposite cuts

For an admitted shift `2|k|<=t-4`, apply (1) to every Hilbert–Schmidt
column of the complete original propagated current

\[
T^{(t-2k-2)/2}T_{\chi_\alpha}T^{(N-t+2k-2)/2}.
\tag{15}
\]

Every power is nonnegative and each end has at least one transfer
step. The original Wilson convolution is smoothing, so these columns
are in the derivative domains. Summing the quadratic-form equality
and bound is legitimate by the complete source bounds. Divide by
their own sum of squared norms, with its original `N^3 Z_N` on both
sides. The signed added electric–magnetic form is thereby bounded by

\[
\frac{2^{32}N^3}{\beta}
=\frac{2^{30}N^3}{\log N}
\tag{16}
\]

times the **unchanged original propagated-current norm**. The original
signed-law normalization is preserved. If the original positive Ward
weight is inserted on the input index `alpha` of (15), apply (1) to
its full positive square root times that column family. This keeps
the same exact weighted input-current denominator and constant.

This application has one additional electric or magnetic output,
in addition to the original current output. It is an even added-source
form. The original heavy Ward residual is an odd source with a single
original output. Equation (16) does not identify those two quantities.

## 5. Terms that survive the original output weight and marked arcs

Keep the actual original weight
`G_+(t)I+(partial_0^c c_1(t)) gamma_0` fixed at `t`.
If that weight acts on the new electric–magnetic output, rather than
the input in (15), the first-order coefficient in `beta` times its
signed cross operator is, by the second line of (4), exactly

\[
-2(\partial_0^cc_1(t))
\left(2\gamma_0\gamma_iL^{-1}F_m^{\rm can}[\lambda^a(x)]L^{-\dagger}\right)^\dagger
\gamma_0\widehat{\chi^B}.
\tag{17}
\]

It multiplies `D_i^a(x)` on its right. Its complete zero-order
companions follow from the same product rule as (5). The coefficient
is a full two-creator plus two-annihilator quadratic. It need not
vanish. It is not the outward Gauss generator: the original derivative
is the incoming-plus two-incident derivative. No physical constraint
or unweighted CAR equality justifies removing (17).

There is an independent placement requirement even in the identity
readout. The original two-arc electric/magnetic source pairing has
a positive transfer power between the differential and multiplication
middles. For any power for which the complete products exist, the
coefficient that would have vanished in (4) now satisfies exactly

\[
\begin{aligned}
&(\widehat{\chi^B})^\dagger T^s
 \left(2\gamma_0\gamma_iL^{-1}F_m^{\rm can}[\lambda^a(x)]L^{-\dagger}\right)
-\left(2\gamma_0\gamma_iL^{-1}F_m^{\rm can}[\lambda^a(x)]L^{-\dagger}\right)^\dagger
 T^s\widehat{\chi^B}\\
={}&(\widehat{\chi^B})^\dagger
 \left[T^s,2\gamma_0\gamma_iL^{-1}F_m^{\rm can}[\lambda^a(x)]L^{-\dagger}\right]
-\left(2\gamma_0\gamma_iL^{-1}F_m^{\rm can}[\lambda^a(x)]L^{-\dagger}\right)^\dagger
 [T^s,\widehat{\chi^B}].
\end{aligned}
\tag{18}
\]

Here `s` is only the existing separation power of the original
complete transfer; the original Ward clock is unchanged. With its
original weight inserted, the same two commutators retain that weight
in their displayed order, and (17) times `T^s` must be added.
For integer powers the exact finite product rule

\[
[T^s,\Phi]=\sum_{j=0}^{s-1}T^j[T,\Phi]T^{s-1-j}
\tag{19}
\]

retains every term; `Phi` is the existing complete source notation.
No inverse transfer or unproved long-arc contraction is introduced.

Opposite shifts and the integrated scalar null refit preserve the
original Ward pairing, as established in [the opposite-cut theorem][opposite].
They do not erase either (17) or (18). A relative bound for those
complete terms in the original odd Ward source is the remaining
supplier needed to use this signed cancellation for B08.3.3.

## 6. Verification and scope

The exact checker retains all six canonical modes and all sixty-four
Fock states, every magnetic plane and all four native spinor outputs.
It checks (4) with non-diagonal real number metrics and full curvature,
the differentiated product rule with noncommuting metric tangents and
complex quadratic connections, the nonzero weighted coefficient,
the exact intervening-transfer commutators, and all displayed integer
budgets. The finite differential fixture checks the ordered polynomial
product rule; it is not a discretization of the physical Haar measure.
The original clover incidence count is independently enumerated on
two periodic spatial lattices. The proof applies at every admitted
period by the local incidence calculation and the bounds above.

Run:

```sh
python3 -I -B verify_signed_electric_magnetic_current_cut.py \
  --source-cache /absolute/path/to/source-cache \
  --output signed_electric_magnetic_current_cut_receipt.json
```

The checker first verifies immutable input byte counts, SHA-256 and
Git-blob identities against the adjacent source manifest. It records
the proof and checker hashes. The author replay passed **4,788 exact
assertions**, including eight immutable source files, fifty-four nonzero
complete weighted coefficients, and all sixty-four states in every
Fock calculation. The new result does not establish the
required full signed numerator at `m=-1/2`, `beta=4 log N`, and does
not request score credit.

[connection]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b598450bd1cd74a22597e4b5b17528f2383b9962/n1/research/november_b08_ward_sign_20261202/current_normalized_heavy_halo/connection/canonical_electric_metric_connection.md
[color]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/cd64048bb5eb0a85b91bf3d5ea5d71c5f403c55a/n1/research/november_b08_ward_sign_20261202/transport_leakage_20261202/original_color_fermion_contraction.md
[electric]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/cd64048bb5eb0a85b91bf3d5ea5d71c5f403c55a/n1/research/november_b08_ward_sign_20261202/complete_electric_outer_cut_coercivity.md
[density]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/cd64048bb5eb0a85b91bf3d5ea5d71c5f403c55a/n1/research/november_b08_ward_sign_20261202/complete_density_transfer_identity.md
[frame]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/cd64048bb5eb0a85b91bf3d5ea5d71c5f403c55a/n1/research/november_b08_ward_sign_20261202/reader_slope_20261202/native_reader_frame_correction.md
[opposite]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c10364a0abfb281db807ac599dd32e61ef0a7814/n1/research/november_b08_ward_sign_20261202/opposite_cut_refit/full_opposite_cut_refit.md
[calibration]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean
[current]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7e9f165bab5eae628409d158ba6c9ec9f38cc2ce/n1/research/stage30_20261124/wilson/ward/current_and_ward.md
