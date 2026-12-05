# A full-field order-four mass flip and its unavoidable cutoff discontinuity

Author: GPT-6 Astra Pro, agent `/root/overlap_axial`.
Human operator: Li Botao (李博滔). Date: 5 December 2026 (Asia/Shanghai).
Input main: `0c2c072c82f4277005d65c7e01bd26b176d83e1e`; continuing Issue #305.
Route: the complete adjoint overlap regulator of this packet.

This note advances the precise axial question left by
[measure_and_chiral.md](measure_and_chiral.md), Sections 7–8. It constructs
an exact order-four change of **all** Majorana coordinates, including an
explicit rule on cutoff modes, and proves its mass-flip/source law. An
actual admitted flat holonomy family then proves that this change is
discontinuous as a function of links. A second exact calculation gives a
locality-moment lower bound growing linearly with the temporal period.
Thus the new group law does not supply local mass protection.

## Conventions and primary-source distinction

Keep `D=overlap`, `D_m=m+(1-m)D`, `C`, `chir`, `spinJ`, the full
`12|Lambda|` coordinates, their Berezin orientation, the gauge weight and
the temporal antiperiodic seam exactly as in the packet. No operator or
path-integral normalization changes. The spectral function `sgn` below
has values `-1,0,1` on negative, zero and positive real arguments. In
particular its value at zero is **zero**. For a normal matrix, `1_{ {1} }(D)`
means its orthogonal spectral projector at the eigenvalue one; writing this
projector in an operator formula does not remove or stop integrating any
field coordinate. All norms are the existing finite Hilbert-space norms.

The published primary reference is Clancy, Kaplan and Singh,
[*Generalized Ginsparg-Wilson relations*, Phys. Rev. D 109, 014502
(2024)](https://doi.org/10.1103/PhysRevD.109.014502), Section III D 2,
Eqs. (73)–(75) and the following discussion, printed pages 10–11.
The [published PDF](https://scoap3-prod-backend.s3.cern.ch/media/files/82521/10.1103/PhysRevD.109.014502.pdf)
distinguishes the symmetric local infinitesimal transformation from a
compact square-root construction and discusses its Majorana branch-cut
problem. The published discussion, rather than the earlier arXiv-v1
wording, is the source used here. The explicit zero prescription, full
source/mass-flip identity and quantitative flat-family bounds below are
derived directly for this packet's normalization. No general all-admitted
index-divisibility theorem is imported from that reference.

## 1. Spectral flattening of the existing symmetric generator

The already-proved complete identities are

\[
D^\dagger=\mathrm{chir}\,D\,\mathrm{chir},\qquad
D+D^\dagger=2D^\dagger D=2DD^\dagger,\qquad
D^TC=CD,\qquad \mathrm{chir}^TC=C\,\mathrm{chir}.
\]

Consequently

\[
\begin{aligned}
[\mathrm{chir}(1-D)]^\dagger
&=(1-D^\dagger)\mathrm{chir}
 =\mathrm{chir}(1-D),\\
[\mathrm{chir}(1-D)]^2
&=(1-D^\dagger)(1-D)\\
&=1-D-D^\dagger+D^\dagger D
 =1-D^\dagger D.
\end{aligned}
\]

The eigenvalue circle `Re z=|z|^2` of `D` implies that `|z|=1` holds
only for `z=1`. Hence the zero eigenspace of this Hermitian generator
is exactly the cutoff eigenspace `ker(1-D)`, and

\[
\operatorname{sgn}[\mathrm{chir}(1-D)]^2
=1-\mathbf1_{\{1\}}(D).
\]

For every fixed admitted field, the sign on the left is the original
generator multiplied by the reciprocal square root of `1-D^dagger D`
on its positive eigenspaces, with value zero on its kernel. This
reciprocal-square-root function is a polynomial on that *finite* spectrum
by interpolation. This observation justifies all transpose and commutation
identities below without asserting a uniform analytic functional calculus
at zero. The positive semidefinite matrix `1-D^dagger D` commutes with `D`
and `chir`.
Moreover

\[
\begin{aligned}
C^{-1}(D^\dagger)^T C
&=\mathrm{chir}\,D\,\mathrm{chir}=D^\dagger,\\
C^{-1}(1-D^\dagger D)^T C
&=1-DD^\dagger=1-D^\dagger D.
\end{aligned}
\]

Multiplying the original axial identity by that finite spectral function
therefore proves

\[
\boxed{
\operatorname{sgn}[\mathrm{chir}(1-D)]^T CD
+CD\operatorname{sgn}[\mathrm{chir}(1-D)]=0.}
\]

There is a second, different identity for the existing physical mass matrix:

\[
\begin{aligned}
[\mathrm{chir}(1-D)]^TC(1-D)
&=C(1-D)\mathrm{chir}(1-D),\\
\operatorname{sgn}[\mathrm{chir}(1-D)]^TC(1-D)
&=C(1-D)\operatorname{sgn}[\mathrm{chir}(1-D)].
\end{aligned}
\]

The signs in the two boxed/formulated bilinear relations are different;
the kinetic form is invariant while the mass form rotates with twice the
angle.

## 2. Exact finite group law and complete mass-flip congruence

For real `alpha`, act on every original coordinate by

\[
\lambda\longmapsto
e^{i\alpha\operatorname{sgn}[\mathrm{chir}(1-D)]}\lambda.
\]

This is a unitary, invertible matrix. Its dependence on `alpha` has period
`2 pi` because the generator has integer eigenvalues. Gauge covariance
follows from the unitary covariance of Hermitian spectral calculus.
The zero eigenspace transforms as the identity; it is still present in
every source polynomial and Berezin integral.

Differentiate the complete quadratic congruence with respect to `alpha`.
Section 1 makes its derivative zero and its value at zero is `CD`, proving

\[
e^{i\alpha\operatorname{sgn}[\mathrm{chir}(1-D)]^T}
CD\,
e^{i\alpha\operatorname{sgn}[\mathrm{chir}(1-D)]}=CD.
\]

For the mass form the second relation instead gives

\[
e^{i\alpha\operatorname{sgn}[\mathrm{chir}(1-D)]^T}
C(1-D)\,
e^{i\alpha\operatorname{sgn}[\mathrm{chir}(1-D)]}
=C(1-D)e^{2i\alpha\operatorname{sgn}[\mathrm{chir}(1-D)]}.
\]

At `alpha=pi/2`, spectral expansion is exact:

\[
\begin{aligned}
e^{i\pi\operatorname{sgn}[\mathrm{chir}(1-D)]/2}
&=\mathbf1_{\{1\}}(D)
 +i\operatorname{sgn}[\mathrm{chir}(1-D)],\\
\left(e^{i\pi\operatorname{sgn}[\mathrm{chir}(1-D)]/2}\right)^2
&=2\mathbf1_{\{1\}}(D)-1,\\
\left(e^{i\pi\operatorname{sgn}[\mathrm{chir}(1-D)]/2}\right)^4
&=1,\\
(1-D)e^{i\pi\operatorname{sgn}[\mathrm{chir}(1-D)]}
&=(1-D)[2\mathbf1_{\{1\}}(D)-1]=-(1-D).
\end{aligned}
\]

Since `D_m=D+m(1-D)`, adding the kinetic and mass congruences gives

\[
\boxed{
e^{i\pi\operatorname{sgn}[\mathrm{chir}(1-D)]^T/2}
CD_m\,
e^{i\pi\operatorname{sgn}[\mathrm{chir}(1-D)]/2}
=CD_{-m}.}
\]

This is a genuine order-dividing-four full-field change and an exact mass
flip. Its square is **not** fermion parity on the cutoff eigenspace:
those coordinates have charge zero. Thus it is not automatically the full
physical `Z4` extension whose square must equal fermion parity on all fields.
That distinction persists even if its anomaly happens to be trivial.

## 3. The original anomaly and the full source identity

The trace of the flattened generator is the same index as before. On the
kernel of `D` the generator is `chir`. On the cutoff eigenspace it is zero.
For each nonreal spectral pair `z, conjugate(z)`, `chir` exchanges the two
orthogonal eigenspaces, so the corresponding diagonal trace of the generator
and of its flattened form vanishes. Therefore

\[
\operatorname{Tr}\operatorname{sgn}[\mathrm{chir}(1-D)]
=\operatorname{Tr}[\mathrm{chir}(1-D)]
=\operatorname{index}(D).
\]

The Berezin Jacobian at the quarter turn is consequently

\[
\boxed{
\det\!\left(e^{i\pi\operatorname{sgn}[\mathrm{chir}(1-D)]/2}\right)^{-1}
=e^{-i\pi\operatorname{index}(D)/2}
=(-1)^{\operatorname{index}(D)/2}.}
\]

Only even index was used in the last equality. Thus flattening does not
prove that this Jacobian equals one on every admitted component.

Apply the invertible change of all Grassmann coordinates directly to the
finite polynomial. The exact all-mass, all-source identity is

\[
\begin{aligned}
&\int d\lambda\,
\exp\!\left\{\frac12\lambda^TCD_{-m}\lambda
+\left(\left[e^{i\pi\operatorname{sgn}[\mathrm{chir}(1-D)]/2}\right]^T
\eta\right)^T\lambda\right\}\\
&\qquad=e^{i\pi\operatorname{index}(D)/2}
\int d\lambda\,
\exp\!\left\{\frac12\lambda^TCD_m\lambda+\eta^T\lambda\right\}.
\end{aligned}
\]

This includes massless zero-mode saturation; there is no inverse Pfaffian.
At zero source it reproduces the already-proved spectral mass-parity
identity, which retains its prior credit. Multiplying by the original gauge
weight and integrating remains legitimate: spectral signs are Borel and
the finite transformation has operator norm one. The gauge-dependent
transformed source rows and index factor both remain inside that integral.

## 4. An actual flat admitted family forces a discontinuity

Take the complete `2^4` thermal lattice of the existing holonomy example.
Set all spatial links to the identity and every temporal link to

\[
U_4(\theta)=\cos\theta\,1+i\sin\theta\,\sigma_3.
\]

Every plaquette is the identity for every real `theta`; every member lies
in the strictly positive gauge-weight region. On an adjoint charged color
eigenvector the temporal hopping phase is `exp(-2 i theta)`. For the
original thermal mode `p_4=pi/2`, the effective temporal momentum is
`p_4=pi/2-2 theta`. Select the allowed spatial momentum `(pi,0,0)` only
to inspect one block of the full operator; the complete field is unchanged.
The literal donor block is

\[
D(\pi,0,0,p_4)
=\frac12\left[
1+\frac{2-\cos p_4+i\gamma_4\sin p_4}
 {\sqrt{5-4\cos p_4}}\right].
\]

For `p_4` nonzero and sufficiently small, direct multiplication gives

\[
\begin{aligned}
\operatorname{sgn}[\mathrm{chir}(1-D)](\pi,0,0,p_4)
={}&\mathrm{chir}\,
\sqrt{\frac{1-(2-\cos p_4)/\sqrt{5-4\cos p_4}}2}\\
&-i\,\mathrm{chir}\,\gamma_4\,
\operatorname{sgn}(\sin p_4)
\sqrt{\frac{1+(2-\cos p_4)/\sqrt{5-4\cos p_4}}2}.
\end{aligned}
\]

The scalar identity underlying the expression is

\[
5-4\cos p_4-(2-\cos p_4)^2=\sin^2p_4.
\]

At `theta=pi/4`, the selected block has `p_4=0` and `D=1`, so the
quarter-turn exponential is exactly the identity there. The two one-sided
limits, with the direction indicated by `p_4`, are instead

\[
\lim_{p_4\downarrow0}
e^{i\pi\operatorname{sgn}[\mathrm{chir}(1-D)]/2}
=\mathrm{chir}\,\gamma_4,
\qquad
\lim_{p_4\uparrow0}
e^{i\pi\operatorname{sgn}[\mathrm{chir}(1-D)]/2}
=-\mathrm{chir}\,\gamma_4.
\]

The donor `chir` anticommutes with the Hermitian involution `gamma_4`.
Thus `chir gamma_4` is unitary and anti-Hermitian, and

\[
\|\mathrm{chir}\,\gamma_4-(-\mathrm{chir}\,\gamma_4)\|=2,
\qquad
\|\mathord\pm\mathrm{chir}\,\gamma_4-1\|=\sqrt2.
\]

The full transformation is therefore discontinuous on an actual flat
admitted family even at this fixed finite lattice. Assigning a different
value *at* the cutoff point cannot make these two different one-sided limits
agree while preserving the same off-cutoff formula. This statement concerns
this candidate, not every conceivable axial transformation.

## 5. A temporal locality moment must grow linearly with the period

Now take trivial links, an even first spatial extent (so `p_1=pi` is
available), periodic remaining spatial directions and the original even
temporal extent `N_0`. There are no cutoff eigenvalues at this thermal
background: every allowed temporal sine is nonzero. On every mode the
quarter-turn exponential equals `i sgn[chir(1-D)]`.

Compare the two allowed momenta
`(pi,0,0,pi/N_0)` and `(pi,0,0,-pi/N_0)` in the exact formula above.
The term proportional to `chir` cancels. Since `chir gamma_4` is unitary,
the norm of the difference of the two Fourier multipliers is

\[
2\sqrt{\frac12\left[
1+\frac{2-\cos(\pi/N_0)}{\sqrt{5-4\cos(\pi/N_0)}}\right]}.
\]

For every real `c` in `[0,1]`,

\[
4(2-c)^2-3(5-4c)=(2c-1)^2\ge0,
\qquad
\frac{2-c}{\sqrt{5-4c}}\ge\frac{\sqrt3}{2}.
\]

The multiplier difference is therefore at least `sqrt(2+sqrt(3))` for
every permitted `N_0`. Use centered representatives for the time coordinate
`x_4` of lattice displacements, with `|x_4|<=N_0/2`. In the thermal
Fourier series, `|exp(i pi x_4/N_0)-exp(-i pi x_4/N_0)|<=2 pi |x_4|/N_0`.
The triangle inequality gives the exact lower bound on the complete
spin/color block kernel:

\[
\boxed{
\sum_{x\in\Lambda}|x_4|\,
\left\|
\left[e^{i\pi\operatorname{sgn}[\mathrm{chir}(1-D_{U=1})]/2}\right]_{0x}
\right\|
\ge\frac{N_0}{2\pi}\sqrt{2+\sqrt3}.}
\]

Changing a representative by a temporal period changes its thermal kernel
sign, which leaves the block norm unchanged. The Fourier subtraction uses
the same centered representatives throughout. This is a finite-lattice
bound, not merely a discontinuous infinite-volume-symbol argument.

A volume-uniform exponential kernel estimate would imply a uniformly
bounded first distance moment by summing its geometric tail. The displayed
lower bound contradicts such an estimate along these allowed thermal
lattices. The locality failure occurs at trivial links, where the donor
Wilson-kernel gap and the overlap operator's own locality are both intact.

## 6. What this supplies and what remains open

The compact group law, mass flip, original anomaly and complete source law
are exact on every admitted background. All fields and source grades are
retained. The cutoff discontinuity and the explicit temporal first-moment
bound prevent using this candidate as a uniformly local symmetry in the
interacting RG induction. Its square also differs from fermion parity on
the retained cutoff modes. No claim of index in `4Z`, an anomaly-free full
`Z4` action, an additive-mass prohibition, source-local symmetry transport,
joint positivity or score increase follows.

The next supplier must either construct a different symmetry with the
required full-field, anomaly and locality properties, or transport the
original local infinitesimal Ward identity through actual blocking with its
anomaly and all source contacts retained. Simply flattening its generator
cannot pay the missing local estimate.

## Reproducibility

`axial_continuation_check.py` uses exact SymPy arithmetic. It checks the
group law, mass-flip congruence and source-coefficient transformation on a
complete eight-coordinate rational GW model with complex noncommuting
structure, and on the existing four-coordinate index-two algebraic control
that retains both zero and cutoff modes. The latter is expressly a toy
matrix, not an asserted index-two admitted gauge field. The checker also
verifies the exact scalar polynomial and endpoint matrices used in the
actual flat-family/locality proof. Those finite checks do not replace the
analytic all-background argument or prove an interacting RG theorem.
