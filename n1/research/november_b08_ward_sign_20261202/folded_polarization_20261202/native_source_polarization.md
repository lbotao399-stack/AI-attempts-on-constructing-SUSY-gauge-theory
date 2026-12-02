# Native source constraints on folded polarization at the negative endpoint

2 December 2026. Task `cliff40-16`, Issue #150, original Wilson–Majorana
B08.3.3; PR #292 input `cd64048bb5eb0a85b91bf3d5ea5d71c5f403c55a`.
Instruction revision: `496b64b7c802cf87e13431a8b22630ea45a352a2`.
Human operator: 李博滔. Author: OpenAI ChatGPT, GPT-6 Astra Pro,
`/root/transverse_physical_bound`. Distinct internal AI review is
recorded separately.

**Inheritance and new scope.** The complete spatial-parity theorem,
its native coherent implementation, and its polarized transition
identity were already proved in [the physical parity supplier][parity].
Section 1 audits their extension to the requested negative endpoint;
none of that symmetry construction is claimed anew. Sections 2–4 give
a new calculation on original periodic SU(2) links. The complete
one-slice Majorana Gaussian has two exactly flat canonical modes on
this admissible background. The original magnetic colour–fermion
contraction does not involve those modes, but the full density
derivative couples them with an explicitly computed coefficient.

Thus a field-independent positive canonical odd gap cannot supply
the desired integrated polarization comparison. The calculation
also explains why this obstruction cannot be transferred to the
physical current without its exact source contraction. It neither
disproves nor proves positivity of the original Ward weight.

## 1. Inherited full parity theorem at the requested mass

Keep

\[
m=-\frac12,\qquad\beta=4\log N,\qquad
3\mid N,\quad N\ge36,\quad t=N/3.
\tag{1}
\]

The native spin convention and both coherent orders are those of
[the complete density identity][density], (2)–(3), (18). Spatial
inversion sends each original spatial link to

\[
U_i(x_0,\mathbf x)\longmapsto
U_i(x_0,-\mathbf x-\widehat i)^{-1},
\qquad
\lambda(x_0,\mathbf x)\longmapsto
i\gamma_0\lambda(x_0,-\mathbf x).
\tag{2}
\]

All spatial coordinates in (2) are taken modulo the original period.
On the entire canonical Fock space its implementation is the inherited
`Gamma(i spatial inversion)`, with
`c(x) -> -i c(-x)` and `c^dagger(x) -> i c^dagger(-x)`.
The spatial shifts are interchanged with their adjoints, after the
same full coordinate permutation. Hence `B_m` is even and `A_can`
is odd. The two phases in each pairing exponential cancel that
last sign. Both original Gaussian exponentials, the determinant,
and every exterior degree remain.

The donor prints a small mass interval, but the density argument uses
only `m>-1`. At (1),

\[
\frac12 I\preceq B_m\preceq\frac{13}{2}I,\qquad
\kappa=\frac17\in(0,1/6).
\tag{3}
\]

Thus the entire density and its inverse are well defined and smooth
on the same compact link space. No further numerical smallness of
the mass appears in [parity], Sections 1–5. Its transfer, physical
Gauss-space, and complete source symmetries therefore hold at (1).

The based-link signs can be checked directly. Link inversion sends
the outgoing left derivative at `x` to minus the incoming right
derivative at `-x`, and conversely. Consequently

\[
D_i^j(x)=L_{(x,i)}^j+R_{(x-i,i)}^j
\longmapsto-D_i^j(-x).
\tag{4}
\]

The four spatial clover words of [current], (4), are interchanged
in pairs, first with third and second with fourth. Their orientation
is retained. For a temporal–spatial clover they are mapped to the
inverses of the fourth, third, second, and first words. Therefore
`F_ij` is even and `F_0i` is odd, including all four leaves and every
periodic boundary edge. Time is unchanged, so the original temporal
Majorana seam and its holonomy remain unchanged.

The native Clifford factors satisfy

\[
-(\gamma_0\gamma_i)\gamma_0=\gamma_i,
\qquad[\gamma_i\gamma_j,\gamma_0]=0.
\tag{5}
\]

Equations (2)–(5), with the full coherent source map, transport both
complete electric and magnetic marks by `i gamma_0`. This includes
both terms in their original electric anticommutator, all density
derivatives and cubic terms, and the same outer transfer factors.
The parity unitary preserves the entire physical Gauss space because
it relabels each local gauge transformation by the reflected site.
It commutes with `T`, and its square is the full fermion parity.
These are the inherited statements, now with their endpoint domain
checked.

In a complete joint transfer/parity basis, formed over every paired
momentum orbit as in [parity], each nonzero original odd-current
transition obeys

\[
\gamma_0\langle r|T_{\Phi}|s\rangle
=\left[-i\frac{\text{parity eigenvalue of }r}
                  {\text{parity eigenvalue of }s}\right]
 \langle r|T_{\Phi}|s\rangle,
\qquad\Phi=\chi,\chi^E,\chi^B,
\tag{6}
\]

where the bracket is `+1` or `-1`. Every state and output spinor
position remains. In particular the inherited folded coefficients
`a_j,b_j` of [slope], (5), satisfy `a_j^2=b_j^2` on each positive-gap
pair in this complete basis. Equal-eigenvalue entries still contribute
to the current norm and retain their zero derivative weight.

Consequently an individual positive-gap transition need not have a
strict spin-depolarization margin. The required gain concerns the
balance of all retained transition channels. The symmetry alone
does not bound that balance. An arbitrary fixed-momentum basis is
not silently assigned these parity labels.

## 2. An exact original-link background with flat canonical modes

Use the original generators `T_j=-i sigma_j/2` and put, at every
spatial site,

\[
U_1=\frac{\sqrt3 I-i\sigma_1}{2},\qquad
U_2=\frac{\sqrt3 I-i\sigma_2}{2},\qquad U_3=I.
\tag{7}
\]

These are exact SU(2) links and are periodic for every required `N`.
They are noncommuting. This is one allowed real gauge configuration,
not a replacement measure or a modification of the coupling family.
The complete periodic spatial Fourier transform diagonalizes its
translation-invariant one-particle operators. All momenta are retained;
we identify two exact canonical modes within that full decomposition.

The original adjoint rotations of (7) have angle `pi/3` about their
respective color axes. The complete zero-momentum block is therefore

\[
B_m\big|_{p=0}
=\operatorname{diag}(1,1,3/2)\otimes I_2.
\tag{8}
\]

The color generators `ad(T_1),ad(T_2)` are the original real
antisymmetric adjoint generators. In the same complete block,

\[
A_{\rm can}\big|_{p=0}
=\frac{i\sqrt3}{2}
 \left[\operatorname{ad}(T_1)\otimes\epsilon\sigma_1
       +\operatorname{ad}(T_2)\otimes\epsilon\sigma_2\right].
\tag{9}
\]

No output spinor is selected in (8)–(9). The following full
six-dimensional matrix identities give its exact kernel:

\[
\begin{aligned}
&(A_{\rm can}^{\dagger}A_{\rm can})
 (A_{\rm can}^{\dagger}A_{\rm can}-\tfrac32 I)=0,\qquad
 \operatorname{tr}(A_{\rm can}^{\dagger}A_{\rm can})=6,\\
&(B_m-I)A_{\rm can}^{\dagger}A_{\rm can}
=\tfrac32(B_m-I).
\end{aligned}
\tag{10}
\]

The trace in (10) is a trace of this one-particle block, not a thermal
reading. Since `A_can^dagger A_can` is positive, its eigenvalues are
zero twice and `3/2` four times. The last identity gives

\[
\dim\ker A_{\rm can}\big|_{p=0}=2,
\qquad
B_m=I\quad\hbox{on that kernel}.
\tag{11}
\]

Complete the two normalized kernel vectors to a unitary basis of
the **whole** `6N^3` canonical space. The number matrix has an
identity block on them. The antisymmetric pairing matrix has zero
rows and columns there: its column assertion follows from the kernel,
and its row assertion follows from antisymmetry. The full Gaussian

\[
F_m^{\rm can}
=e^{-c^TA_{\rm can}c/2}\det B_m\,\Gamma(B_m^{-1})
 e^{-c^\dagger A_{\rm can}^\dagger(c^\dagger)^T/2}
\tag{12}
\]

therefore acts as the identity on the entire four-state Fock factor
of these two modes, tensor the full Gaussian on all remaining modes.
No occupation or momentum has been removed. Occupying either flat
mode leaves a density eigenvalue unchanged and reverses fermion
parity. Thus no strictly positive odd canonical energy separation
can hold for every original link configuration at (1).

This statement concerns the original one-slice density. It does not
assert a zero energy difference of the integrated physical transfer
`T=M_g K M_g`: `K` still integrates all gauge configurations and
does not preserve a chosen background.

## 3. The actual magnetic color contraction does not read these modes

Multiplying the four original clover words at (7), with the original
normalization, gives exactly

\[
\frac12\operatorname{tr}_{\mathbf2}
 (U_1U_2U_1^{-1}U_2^{-1})=\frac78,
\qquad
\sum_{p\in\mathrm{clover}_{12}}(U_p-U_p^{-1})=-3i\sigma_3,
\tag{13}
\]

and hence

\[
F_{12}=-\frac{3i}{8}\sigma_3=\frac34 T_3,
\qquad F_{13}=F_{23}=0.
\tag{14}
\]

The kernel in (11) has zero third-color coefficient, as follows
already from `B_m=I` and (8). The exact magnetic contraction
`sum_{i<j,a} gamma_i gamma_j F_ij^a lambda^a` therefore has zero
coefficient on those two canonical modes. The full canonical
balancing row `B_m^(-1/2)c` from [connection], (6), preserves this
orthogonality. The opposite coherent creator row has the same
zero coefficient.

The full spatial sum of the constant coefficient (14) selects its
zero-momentum Fourier coefficient by the exact periodic sum. Every
other canonical mode remains in the density and in the physical
state space. In the complete canonical basis of Section 2, the
magnetic source contains no annihilator or creator of either flat
mode. It still acts on the full tensor product and retains every
occupation of those modes.

Thus the flat canonical modes do not by themselves refute a
source-specific spectral estimate for the actual magnetic current.
Replacing the color contraction by a scalar fermion count would
miss this exact cancellation.

## 4. The differentiated full density destroys that decoupling

Vary every direction-one link in (7) by the original left action
`U_1 -> exp(s T_1) U_1`, leaving the other links fixed. The derivative
below is at `s=0`. This is a real compact-group variation. It
preserves translation invariance, so its full one-particle derivative
also retains every momentum block. On the block in (8),

\[
\begin{aligned}
\frac{dB_m}{ds}
&=\frac{\sqrt3}{2}\operatorname{diag}(0,1,1)\otimes I_2,\\
\frac{dA_{\rm can}}{ds}
&=\frac i2\operatorname{ad}(T_1)\otimes\epsilon\sigma_1.
\end{aligned}
\tag{15}
\]

For every unit vector of the two-dimensional kernel in (11), the
squared norms of its images under the two derivatives in (15) are
`3/8` and `1/8`. Their sum is exactly `1/2`.
In particular the flat-mode decoupling is not preserved by this
original gauge derivative.

There is a complete Fock calculation of the same effect. The exact
inverse coherent conjugation from [source] is, in the canonical
normalization,

\[
(F_m^{\rm can})^{-1}cF_m^{\rm can}
=B_m^{-1}c-B_m^{-1}A_{\rm can}^{\dagger}(c^\dagger)^T.
\tag{16}
\]

Take any unit canonical annihilator belonging to the kernel (11),
as a fixed linear combination of the original annihilators. It
commutes with the full density at (7). Differentiate (16) before
contracting that fixed coefficient. The two complete coefficient
matrices on the right are

\[
\begin{aligned}
&-B_m^{-1}\frac{dB_m}{ds}B_m^{-1},\\
&B_m^{-1}\frac{dB_m}{ds}B_m^{-1}A_{\rm can}^{\dagger}
 -B_m^{-1}\frac{dA_{\rm can}^{\dagger}}{ds}.
\end{aligned}
\tag{17}
\]

For either of the two orthonormal flat-mode rows, and for every
unit linear combination of them, the resulting annihilator and
creator coefficient squares are respectively

\[
\frac38,\qquad\frac1{32}.
\tag{18}
\]

Their anomalous CAR anticommutator is zero; their ordinary CAR
anticommutator is `(13/32) I` on the entire Fock space. The linear
operator is therefore a scaled complete canonical annihilator,
whose squared operator norm is exactly `13/32`. Equivalently,

\[
\boxed{
\left\|(F_m^{\rm can})^{-1}
 \left[\text{unit flat-mode annihilator},
                 \frac{dF_m^{\rm can}}{ds}\right]\right\|^2
=\frac{13}{32}.}
\tag{19}
\]

All remaining modes are retained in (19). Uniform variation keeps
the Fourier blocks separate, and (16) is an identity on the whole
original canonical space; the other blocks do not supply omitted
terms in the selected coefficient row. The opposite coherent order
is its full adjoint and has the same norm.

At this background left and right color-one variations of `U_1`
agree, since `U_1` commutes with `T_1`. Summing the actual incoming-plus
derivatives over all original sites gives
`sum_x D_1^1(x)=2 d/ds` on this homogeneous variation. The number of
links is already included in that uniform derivative. Thus (19)
has the exact value `13/8` for the original summed derivative.

The scalar Wilson multiplication does not remove this effect. Since
it commutes with every canonical row and the flat-mode row commutes
with `F_m^can` at (7),

\[
(vF_m^{\rm can})^{-1}
 [\text{unit flat-mode annihilator},\,d(vF_m^{\rm can})/ds]
=(F_m^{\rm can})^{-1}
 [\text{unit flat-mode annihilator},\,dF_m^{\rm can}/ds].
\tag{20}
\]

The original electric source contains its rooted derivative of
this complete density, in two distinct coherent orders. Equations
(19)–(20) show why its density terms cannot inherit the magnetic
decoupling of Section 3. They do not identify a selected canonical
row with the physical current or bound the full sum of electric
sources by that row.

## 5. Consequence for the actual polarization task

The original folded Ward comparison still uses all transitions,
both thermal orientations, the signed physical normalization, and
the full current `chi=chi^E+chi^B`. The native positivity
`G_+>0` proved in [slope] remains valid. Section 1 shows that its
further polarization control must compare the complete opposite
parity weights; a strictly positive deficit in every individual
transition is unavailable.

Sections 2–4 rule out obtaining that comparison from a purported
field-independent odd gap of the one-slice density. They also show
why such a gap failure is not a counterexample for the original
source: the real magnetic contraction removes this particular
flat-mode coefficient, whereas the differentiated density does not.
The full electric derivative, cubic terms, and original transfer
arcs must still be bounded together.

No numerical lower bound for the integrated opposite-parity balance,
positive original Ward weight, or negative original numerator is
proved here. The fixed-background identities are exact for every
required period; they do not replace any interacting gauge integral.
No score is assigned by this note.

## 6. Exact verification

The adjacent verifier checks the original fundamental links and all
four clover words, their real adjoint rotations, the entire canonical
block (8)–(10), both original coherent orders, and the full 64-state
Gaussian factor with its exact derivative. It retains every state of
that six-mode check and verifies the normalized complete-CAR norm
`13/32`. The analytic Fourier and full Gaussian argument above
establishes the stated all-period background identities; the finite
check does not evaluate the physical transfer spectrum.

Run from this directory:

```sh
python3 -I -B verify_native_source_polarization.py \
  --source-cache /absolute/path/to/source-cache \
  --output native_source_polarization_receipt.json
```

The manifest pins every imported source byte, Git blob and SHA-256.
The receipt binds the proof, verifier and manifest. No proof-assistant
verification or unrestricted interacting gauge quadrature is claimed.

[parity]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_bv_longitudinal_20261130/parity/complete_physical_parity_resolution.md
[current]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7e9f165bab5eae628409d158ba6c9ec9f38cc2ce/n1/research/stage30_20261124/wilson/ward/current_and_ward.md
[source]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7e9f165bab5eae628409d158ba6c9ec9f38cc2ce/n1/research/cliff40_20261126/15/b08_signal/determinant/sources/source_transfer_theorem.md
[connection]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7afea40e945d02113c0045ad58025cbc67d4ed1d/n1/research/november_b08_ward_sign_20261202/current_normalized_heavy_halo/connection/canonical_electric_metric_connection.md
[density]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4c0b7dd456020c8b721e2b034e493e4e83934808/n1/research/november_b08_ward_sign_20261202/complete_density_transfer_identity.md
[slope]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/cd64048bb5eb0a85b91bf3d5ea5d71c5f403c55a/n1/research/november_b08_ward_sign_20261202/reader_slope_20261202/spectral_reader_slope.md
