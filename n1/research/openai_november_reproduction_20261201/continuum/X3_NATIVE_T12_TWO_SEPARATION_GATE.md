# Native \(T_{12}\): exact two-separation marked channel and a sufficient reduction

Purpose: find a concrete signed same-history even input for the
prelimit double Ward witness. This is a source construction and a
sharp positive-matrix lower criterion, not a proof of the needed
continuum lower. It does not apply the bounded bare magnetic
Maxwell law to a physically renormalized composite tensor.

Original inputs: [Wilson clovers, spin seam and kinetic normalization](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/stage30_20261124/wilson/ward/current_and_ward.md),
[native AP marked transfer and centered kinetic blocks](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/67167043b2f05b73e0702288bc2166124b533887/n1/research/openai_november_reproduction_20261201/finite_interfaces/original_graded_clover_reflection.md),
and [undivided finite stress/coincident source algebra](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/67167043b2f05b73e0702288bc2166124b533887/n1/research/openai_november_reproduction_20261201/finite_interfaces/NATIVE_MAJORANA_COINCIDENT_STRESS_SOURCE.md).

## 1. Concrete microscopic shear direction, not a claim of unique stress

Let \(h(x)\) be a real site multiplier. Define the native
gauge and fermion off-diagonal response channels by
\[
 \begin{split}
 G(h)&=g^{-2}\sum_x h(x)\sum_{\rho=0}^3\sum_c
                           F_{1\rho}^c(x)F_{2\rho}^c(x),\\
 D_i(h)&=\tfrac12(h\nabla_i^c+\nabla_i^c h),\\
 M(h)&=\tfrac12 C(\gamma_1D_2(h)+\gamma_2D_1(h)),\qquad
 L(h)=\tfrac12\lambda^T M(h)\lambda .
 \end{split}                                                   \tag{1}
\]
Here \(g^2=4/\beta\), \(F\) is the original complete oriented
clover, \(\nabla_i^c=(T_i-T_i^\dagger)/2\) is the original
spatial fine difference, and \(\lambda\) is the canonically
normalized Wilson–Majorana row. In particular the gauge term
has the \(\rho=0\) electric–electric and \(\rho=3\)
magnetic–magnetic pieces, not just a spatial square.
The symmetric h average retains both neighboring guard
sites and the exact original spin seam signs if applicable.
For spatial real adjoint shifts,
\((D_i(h))^T=-D_i(h)\), while \(C\gamma_i\) is symmetric,
so \(M(h)^T=-M(h)\). Thus this is a legitimate strictly
native skew Majorana source matrix with no added flavor.

These coefficients track the usual tree shear with the
following explicit convention: \(g_{12}=g_{21}=h\) at
flat metric, \(T_{12}=-\partial_h S\), and inverse
vierbein variation \(-(\delta_{a1}\delta_{i2}+
\delta_{a2}\delta_{i1})h/2\). In the continuum gauge
quadratic \(F_{\mu\nu}^c F_{\rho\sigma}^c
g^{\mu\rho}g^{\nu\sigma}/(4g^2)\) this yields G; the
canonical Majorana kinetic shear gives L. At finite
cutoff we choose the accompanying Wilson term shear
to be zero for this **affine source definition**.
One must still match this basis, possible other allowed
dimension-four rows/improvement and contact terms to
the actual stress Ward normalization on the same
history. Equivalence to a nonlinear metric deformation
is not claimed. If such a deformation is used instead,
retain its genuine second-variation seagulls; local
seagulls have no overlap between the distinct guarded
t and s supports used here.

A proper spatial rotation reversing axes 1 and 3 about
the source sends the off-diagonal channels to minus
themselves. The original cubic regulator and the real
spin seam in each direction are invariant under this
reversal (moving a seam is an exact site spin change).
Thus this scalar tensor component has zero one-point
function at the symmetric cubic cutoff in these units.
One can equivalently keep the explicitly connected
normalization below. This removes identity mixing;
no claim of automatic finite mixing/wave renormalization.

At tree scale a local tensor is \(a^{-4}\) times (1):
the gauge clover supplies two powers of a per F and
the canonical gluino/finite difference gives
\(a^{3/2+3/2+1}\). For a spatial test f at physical
time t, form the **raw spatial sum** \(B_i(t)
=\sum_{\mathbf x} f(a\mathbf x)\,O_{i,N}(t,\mathbf x)\)
where \(i=g,f,\ldots\) labels gauge, fermion, and any
genuine improvement channels. The candidate normalized
one-slice tensor is
\[
                   A_N(t)=a^{-1}\sum_i z_{i,N}B_i(t)
\tag{2}
\]
because the spatial cell weight is \(a^3\); all additional
wave/normalization and mixing coefficients go in the same
\(z_{i,N}\) at both separations. A physical time-smearing
adds its own cell weights, not a replacement of \(a^{-1}\)
at a single slice. The dimension-four normalization in
(2) is not established for this composite by the present
argument.

## 2. Exact same-history two-source coefficient, including singular fields

For two disjoint guarded source placements h,k denote
their gauge source values by \(G_h,G_k\), and native skew
fermion shear matrices by \(M_h,M_k\). At fixed compact U,
set \(A=CD_W\), and use the affine generating factor
\[
   \exp(sG_h+tG_k)\operatorname{Pf}(A-sM_h-tM_k)
\tag{3}
\]
in the original gauge integral and its original charge
orientation. This comes directly from inserting
\(+s(G_h+\frac12\lambda^TM_h\lambda)\) and analogously
for t in the original Berezin exponential. Its mixed
coefficient is the actual two-point numerator, not a
sampled product of single derivatives. In an invertible
chart, with \(R=A^{-1}\), it equals
\[
 \operatorname{Pf}(A)\Big[
       (G_h-\tfrac12\operatorname{Tr}R M_h)
       (G_k-\tfrac12\operatorname{Tr}R M_k)
         -\tfrac12\operatorname{Tr}(R M_h R M_k)\Big].
\tag{4}
\]
The negative last term is the exact fermion determinant
contraction. It is retained even on disjoint supports.
The coefficient of (3), **not its separately divided
terms** in (4), extends at every singular field by the
true oriented complementary Pfaffian formula. The
symmetric matched thermal gauge integral uses the actual
AP heat kernels and the original same-mass \(Z_N\).
Its connected normalized value is
\(\partial_s\partial_t\log Z_N(s,t)|_0\),
with the two true original first derivatives for the
vacuum subtraction. The same center/source dictionary
is used at both chosen times. A proof conditional on
an individual fixed gauge Pfaffian or on a variational
replacement positive vacuum would not prove this value.

Equivalently, in the native transfer each spatial fermion
bilinear is placed in its complete coherent map, not a
product of divided CAR factors. In temporal gauge on the
unmarked local guards, the two electric clovers consist
of their original future and past based kinetic leaves.
If their two scalar gauge coefficients mark the same
kinetic step, **both stay inside that single original
kernel** as a product of coefficients; if they fall on
different steps, each marks its actual step in order.
The magnetic clovers and native even fermion slot use
their original spatial multipliers. This yields genuine
guarded width-two blocks. In constructing the shear
inputs one can use the reflection-even real block
\((J+J^\dagger)/2\) of each coefficient if needed,
defined as the average of the literal stencil and
its canonically reflected stencil. This retains both
electric leaf orientations and has the same smooth
time-reflection-even tree shear in (1). It is an explicit
source convention at finite cutoff, not a post hoc
replacement in a norm calculation. Pad all blocks to
a common width w by exact unmarked transfer powers
so the physical support ends and elapsed time agree.
No projector is inserted between open contracted
electric color legs.

## 3. One actual positive matrix to estimate at the two physical separations

Let \(B_i\) henceforth denote these center-aligned raw
spatial-summed selfadjoint blocks \(J_i\). Define their
real mixed Gram at admitted fine separation u by
\[
 {\cal G}_{ij,N}(u)=Z_N^{-1}\Re\operatorname{Tr}_{\rm phys}
                 (T^{N-u-w}J_i T^{u-w}J_j).
\]
No unphysical replacement by a vacuum Hilbert norm
at fixed thermal time is made. The common physical
transfer eigenbasis and Hermitian pair interchange,
**including equal gaps**, give a positive matrix
cosh measure with argument \((N/2-u)E\) on \(E\ge0\).
In particular at \(u_1<u_2\le N/2\),
\[
       \Delta_N={\cal G}_N(u_1)-{\cal G}_N(u_2)\succeq0 .
\tag{5}
\]
The unsubtracted time-independent centers cancel in
this difference, which can therefore also be computed
from the connected version of (3). This positivity is
for the original full physical signed transfer, not
pointwise positivity of (4).

Partition the basis into the gauge channel g and the
other genuine candidate tensors \(R\) (starting with the
Majorana one). The exact sharp lower independent of the
choice of other mixing coefficients is
\[
 z_N^T\Delta_N z_N\ge |z_{g,N}|^2
       \big[\Delta_{gg,N}-\Delta_{gR,N}
               \Delta_{RR,N}^{+}\Delta_{Rg,N}\big] .
\tag{6}
\]
The positive semidefinite range condition at a singular
block makes this ordinary quadratic completion with
Moore–Penrose inverse; do not invert a null channel.
For two channels it is
\(\Delta_{gg}-|\Delta_{gf}|^2/\Delta_{ff}\), using
\(\Delta_{gg}\) if the fermion block is zero. Thus a
positive actual gauge-only lower does **not** guarantee
a full tensor lower if a normalized gauge and fermion
component cancel. The sharp local proof target for a
fixed protected gauge coefficient \(|z_{g,N}|\ge c_z>0\)
is a lower on this gauge shear **orthogonal to all
retained signed source channels**.

Choose fixed physical \(0<r_1<r_2\), with
\(a u_i\to r_i\), a common actual f and guarded source
shapes at each cutoff, and compare after the true
fixed-period cutoff and then selected vacuum. A
uniform positive limit inferior for \(a^{-2}\) times
the bracket in (6) in those ordered limits gives
a nonzero even translation form at fixed physical
step \(r_2-r_1\), as in
x3_even_probe_normalization_and_vacuum_energy.md.
This can instead be checked directly for the specified
z vector if its full normalization is already proved.
For a two-channel sufficient stronger condition one
may show \(\Delta_{gg}\ge c_g a^2\) and
\(|\Delta_{gf}|\le q\sqrt{\Delta_{gg}\Delta_{ff}}\)
with fixed \(q<1\); then the bracket is at least
\((1-q^2)c_g a^2\). The same-history cross estimate
is on the **difference** of the two actual separated
full stress polynomials, not just each vacuum source.
At fixed AP temperature a positive difference may
be a thermal transition, so the selected-vacuum step,
or an equivalent absolute incoming-energy estimate,
remains required. No mass gap is needed for (5)–(6).

## 4. Precise weak-UV donor comparison that would close this even witness

A concrete proposed comparison is the physically renormalized
\(T_{12}\) difference matrix on a small **fixed physical**
r and 2r in the selected same-history vacuum, using
\(f_r(\mathbf x)=r^{-3}f(\mathbf x/r)\) with
\(\widehat f(0)\ne0\) and the same f at both separations.
After the genuine continuum normalization in (2), the
decoupled Maxwell and Majorana reference has vanishing
connected gauge–fermion cross, and gauge \(\Delta>0\).
For the latter: the spatial off-diagonal Maxwell shear
creates pairs of transverse photons. For momenta along
opposite spatial direction 3, polarize the first along
1 and the second along 2; their E1E2 and B1B2
contributions add and do not cancel. Nearby momenta
then give a positive continuum spectral density under
such a spatial smear. This reference difference has
order \(r^{-8}\) by the free dimension-four scaling,
with a positive coefficient. A relative Schur bound
can use the matched fermion channel and all retained
improvement channels, rather than an assumed absence
of mixing. This reference computation is about the
**renormalized continuum probe**, not the bare
bounded clipped marker proven null under unrescaled
macroscopic smearing.

Thus the useful donor transfer is a marked RG
estimate for the two *affine native shear derivatives*
of the original signed family at these support points,
including the vacuum/free-energy subtraction and
the actual connected term in (4), plus an unambiguous
normalization of \(z_g\). Matching a gauge action
density, an abstract pure-YM stress tensor, or
a pure determinant pressure elsewhere does not
satisfy (6). Neither the fixed-slice bounded-moment
estimates nor the microscopic contact floor controls
the \(a^2\) two-time raw covariance scale. No positive
margin on the actual renormalized near-pole
\(T_{12}\) has been proved here; this is a concrete
two-separation target for the donor port and no
score change.

**Null-channel diagnostic and weaker even probe.** Absolute
matrix entry convergence to a block-diagonal reference is not
by itself enough for the mixing-uniform Schur lower when an
improvement block is null in the reference. The positive
matrices \(\begin{pmatrix}1&\varepsilon\\
\varepsilon&\varepsilon^2\end{pmatrix}\) approach a diagonal
reference with positive gauge entry yet have identically
zero Schur complement. Either match a nondegenerate
retained quotient or prove the relative projection margin
in (6) against the actual near-null rows. A different
sufficient check is convergence to a block-diagonal
reference for a **proved uniformly bounded** actual mixing
vector \(z_N\) whose gauge coefficient stays bounded below;
then small absolute matrix error is sufficient. The even
double Ward witness does not itself demand that the even
probe be the canonical stress: if a gauge-only shear
composite is independently renormalized as an actual
nontrivial even operator, its own two-time lower would
also serve. The Schur condition is needed when using the
full canonical \(T_{12}\) without choosing away any
fermion mixing.

The marked \(Z_N(s,t)\) is an exact analytic germ at
\(s=t=0\) with \(Z_N(0,0)>0\) and exact normalized
derivatives; no reflection positivity is asserted for
arbitrary finite nonzero affine shear sources in (3).
The positivity in (5)–(6) is derived only from the actual
unmarked physical transfer and its reflected marks.
