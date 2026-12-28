# The two-plane reference in the physical spin and color frames

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Li Botao, operator. OpenAI Codex GPT-6 /root.
Adjoint overlap after D08, D09 and F05. Magnetic reference for U14–U17.
Input main **bfb7a921d0057696512c8b93a2c8dcc48c003eb8**.

Use the auxiliary P of [Vacuum energy §1](overlap_vacuum_energy_zero_dec26.md)
and the side and trajectory of [Pair §1](../mass_gap_20261227/gap_twisted_pair_dec27.md).
The real ensemble A keeps all four antiperiodic axes. P has periodic spin.
The alternative below uses the actual
[magnetic connection](../mass_gap_native_p_coercivity_20261228/NativePConnection947Binding.lean)
and [neutral lift](../mass_gap_native_p_alternative_20261228/NativeMagneticNeutralLift947.lean).
Only its cocycle must agree with P. No deformation to a self-dual
connection is used.

## 1. Cover and lift

Divide coordinates by the physical side $d$. In the magnetic calculation
first use the coordinates $x^1,x^2,x^3,x^4$ on the unit cover.
The field $A$ is Hermitian, with $\nabla_\mu=\partial_\mu-i A_\mu$
on fundamental columns and $\nabla_\mu v=\partial_\mu v-i[A_\mu,v]$
in the adjoint. Start with the Pauli matrix $\sigma_3=\operatorname{diag}(1,-1)$ and
$$
 A=\pi(x^1\,dx^2+2x^3\,dx^4)\sigma_3,\qquad
 \Omega(k,x)=\exp\!\left(i\pi(k^1x^2+2k^3x^4)\sigma_3\right)
$$
for a winding $k\in\mathbb Z^4$. For another winding $l$,
$$
 \begin{aligned}
 \Omega(k,x+l)\Omega(l,x)&=(-1)^{k^1 l^2}\Omega(k+l,x),\\
 A(x+k)&=\Omega A(x)\Omega^{-1}-i(d\Omega)\Omega^{-1}.
 \end{aligned}
$$
The second-plane contribution to the first identity is
$\exp(2\pi i k^3 l^4\sigma_3)=1$.

For $m=1,2$ and a residue $0\le j<m$, the scalar in
[the normalized ground cover](../mass_gap_magnetic_smooth_grid_20261228/MagneticGroundCover947.lean)
is
$$
 \operatorname{normalizedTheta}_{m,j}(s,t)
  =(2m)^{1/4}
    \sum_{\substack{k\in\mathbb Z,\ k\equiv j\pmod m\\
                     \mathrm{Fourier\ modes}}}
         \exp\!\left(-\pi m(s-k/m)^2+2\pi i k t\right).
$$
Indeed the squared norm before normalization is
$\int_{\mathbb R}\exp(-2\pi m s^2)\,ds=(2m)^{-1/2}$.
Different residues have zero inner product by the $t$ integral.
All derivatives on compact sets are bounded by Gaussian sums times
polynomials. Translation of $s$ by one gives the multiplier
$\exp(2\pi i m t)$, and translation of $t$ by one leaves the sum fixed.
The equation
$(\partial_s+i(\partial_t-2\pi i m s))\operatorname{normalizedTheta}_{m,j}=0$
holds term by term.

Write $\phi$ for the product with $(m,j)=(1,0)$ on the first plane and
$(2,0)$ on the second. For a fixed $\epsilon>0$ add to $A$ the one-form
$$
 \epsilon
 \begin{pmatrix}0&\phi\\\overline{\phi}&0\end{pmatrix}dx^1.
$$
Conjugation by $\Omega$ multiplies the upper right entry by the
product of the two scalar transition phases. The connection therefore
keeps the displayed transformation law. Use the pullback by
$(x^1,x^2,x^3,x^4)\mapsto(x^1,x^2,-x^3,x^4)$ for both connections on
the physical auxiliary lattice. The same reflection acts on the winding.
It leaves $(-1)^{k^1l^2}$ unchanged. The reason for this choice is §2.

The constant P lifts with the same multiplication law are
$\gamma(k)=(i\sigma_2)^{k^2}(i\sigma_1)^{k^1}$.
At a lifted vertex $x+k$, $x$ the chosen representative, change the
frame by $\gamma(k)\Omega(k,x)^{-1}$, with reflection understood in
$\Omega$. For a further shift $l$ the new change of frame is
$\gamma(l)$ times the old change times $\Omega(l,x+k)^{-1}$,
since the two central signs cancel. This is
[the actual reframe](../mass_gap_native_p_alternative_20261228/NativePActualLift947.lean)
with identity base. Use $t=1/n$ for the step in direction $e_i$ on an $n$-site
side. On the reflected cover the matrix from $x+t e_i$ back to $x$
is the following [edge](MagneticGrid/ThetaEdge.lean). For $i=1$ put
$z=-it\epsilon\phi(x^1,x^2,-x^3,x^4)/2$, where the $i$ in $-i$ is
the imaginary unit. In the other directions the transition is diagonal.
$$
 \begin{aligned}
 U_1(x,t)&=\frac1{1+|z|^2}
       \begin{pmatrix}1-|z|^2&2z\\-2\bar z&1-|z|^2\end{pmatrix},\\
 U_i(x,t)&=\exp\!\big(-i\pi t(x^1(e_i)^2-2x^3(e_i)^4)\sigma_3\big)
                        \quad(i=2,3,4).
 \end{aligned}
$$
The first matrix uses the row value of $\phi$. The identity
$(1-|z|^2)^2+4|z|^2=(1+|z|^2)^2$ proves unitarity and determinant
one. In every direction $U_i(x,0)=1$ and
$\partial_t U_i(x,0)=-i A_i(x)$ with the pullback understood.
Use the inverse of the forward matrix at the previous row for
a reverse step. Under translation by $k$, the off-diagonal entry
of $U_1$ acquires the square of the upper diagonal phase of
$\Omega(k,x)$. In the other directions the angle increment is
$-\pi t(k^1(e_i)^2-2k^3(e_i)^4)$. Thus
$$
 U_i(x+k,t)=\Omega(k,x)U_i(x,t)\Omega(k,x+t e_i)^{-1}.
$$

For a step ending at a representative $y$ plus winding $k$, the
stored link is $U_i(x,t)\Omega(k,y)\gamma(k)^{-1}$.
After the P seam insertion this gives $U_i(x,t)\Omega(k,y)$,
as in [forward_link](MagneticGrid/GridLift.lean).
Interchanging the order of the two final rotations in a square
multiplies the two-step product by $(-1)^{k^1 l^2-l^1 k^2}$.
The conversion from the seam product to the original P square has
the same factor. Cancellation leaves exactly
$$
 U_i(x,t)U_j(x+t e_i,t)
             \big(U_j(x,t)U_i(x+t e_j,t)\big)^{-1}.
$$
At $t=0$ the square is one, and both two-step derivatives are
$-i(A_i+A_j)(x)$. Its second derivative is bounded on the compact
set of representatives and $0\le t\le1$ by the smooth formulas
above. Hence its fundamental chord is at most $C n^{-2}$.
Changing each link by chord less than $n^{-4}$ adds at most $4n^{-4}$
by telescoping with unitary factors. See
[GridSquare](MagneticGrid/GridSquare.lean) and
[GridPatch](MagneticGrid/GridPatch.lean). This open product patch
is in the original P variables.

## 2. Frame calculation

For the three adjoint rows write the complex matrix as
$\left(\begin{smallmatrix}z&p\\q&-z\end{smallmatrix}\right)$.
Its charged and neutral norm squared in
[the smooth floor](../mass_gap_native_p_smooth_floor_20261228/NativeMagneticColorL2947.lean)
is $|p|^2+|q|^2+2|z|^2$ per spin. Its isometric coordinates in
the actual $i\sigma_j$ basis are
$$
 \left((p+q)/\sqrt2,\ i(p-q)/\sqrt2,\ \sqrt2 z\right).
$$
In fact the resulting matrix is $i\sqrt2$ times the displayed matrix.
This scalar commutes with every adjoint transport. The magnetic real
structure $(p,q,z)\mapsto(\bar q,\bar p,\bar z)$ becomes ordinary
coordinate conjugation. The factor two is forced by the color trace.
See [ColorRead](MagneticGrid/ColorRead.lean).

For the four components $v_0,v_1,v_2,v_3$ in
[the magnetic spin frame](../mass_gap_magnetic_reference_20261228/MagneticSpin947.lean)
use the unitary $Sv=(-iv_0,iv_3,-v_1,v_2)$.
Call the four magnetic matrices $g_\mu$ and their ordered product
$\operatorname{chirality}$. In the order of
[the donor matrices](../mass_gap_u01_finite_input_20261228/ActualFiniteSU2OverlapU01.lean)
the Clifford actions $\gamma_\mu$, the grading $\Gamma$ and the real
skew matrix $J_{\rm spin}$ satisfy
$$
 \begin{aligned}
 (\gamma_1 S,\gamma_2 S,\gamma_3 S,\gamma_4 S)
    &=(Sg_1,Sg_2,-Sg_3,Sg_4),\\
 \Gamma S&=-S\operatorname{chirality},\\
 J_{\rm spin}\overline{Sv}
    &=S(\bar v_3,-\bar v_2,\bar v_1,-\bar v_0).
 \end{aligned}
$$
For instance $\gamma_3 Sv=(iv_1,iv_2,v_0,v_3)=-Sg_3 v$.
Thus the third derivative and third Clifford sign change together,
including the third connection component. The charge form is still
$C=-J_{\rm spin}\Gamma$. Magnetic slots $0,3$ give physical plus
and $1,2$ give physical minus. These equalities, including the charge
operation, use the entries of the two actual frames in
[SpinRead](MagneticGrid/SpinRead.lean). The constant frame changes
do not introduce an antiperiodic spin seam in P.

## 3. The two smooth inequalities

Use $\gamma^\mu\nabla_\mu$ after the pullback and frame changes.
Before the perturbation the two upper-right charged ground columns are
the two products above with residues $(0,0),(0,1)$, in magnetic spin
slot 0. Their real partners are the lower-left columns in slot 3.
They are null by the scalar first-order equations of §1 and the four
displayed magnetic spin actions in the source. The neutral four
constant columns are null. Each takes just one spin component of
size $1/\sqrt2$ in $z$. Thus the displayed orthonormal families have
six plus and two minus columns.

Let $v$ be any smooth section and $v_0$ its orthogonal projection
onto those eight columns. The
[positive](../mass_gap_magnetic_four_dimensional_20261228/MagneticPhysicalProductFloor947.lean)
and [negative](../mass_gap_magnetic_four_dimensional_20261228/MagneticNegativeProductFloor947.lean)
charged estimates have squared lower bound
$\min(4\pi,8\pi)=4\pi$ on the respective complements. The periodic
[neutral estimate](../mass_gap_magnetic_neutral_full_20261228/MagneticNeutralPhysicalFloor947.lean)
has squared lower bound $(2\pi)^2$, with factor two on both sides.
Consequently at $\epsilon=0$,
$$
 \|\gamma^\mu\nabla_\mu v\|_2^2\ \ge\ 4\pi\|v-v_0\|_2^2.                 \tag{1}
$$

For the perturbation the additional Dirac rows per unit $\epsilon$
are, before the frame change,
$$
 (2i\phi g_1 z,\ -2i\bar\phi g_1 z,\
           i\bar\phi g_1p-i\phi g_1q).
$$
On the neutral opposite constants $(0,a,b,0)$ the two charged
ground inner products are $(2ib,2ia)$ with the negative reader
orientation fixed in
[the two readers](../mass_gap_native_p_smooth_floor_20261228/NativeMagneticPhysicalRows947.lean).
Their squared norm is $4(|a|^2+|b|^2)$ and the input squared norm is
$2(|a|^2+|b|^2)$. The unperturbed Dirac image has zero readings by
Green's identity. In particular, for the opposite section split
$v=v_0+(v-v_0)$, if the perturbed image has norm $s$ and the additional
operator has norm at most $B$ per unit $\epsilon$, then
$$
 \begin{aligned}
 \sqrt2\,\epsilon\|v_0\|_2
   &\le s+B\epsilon\|v-v_0\|_2,\\
 \sqrt{4\pi}\|v-v_0\|_2
   &\le s+B\epsilon(\|v_0\|_2+\|v-v_0\|_2).
 \end{aligned}
$$
For $B\epsilon(1+B/\sqrt2)\le\sqrt{4\pi}/2$ the second line gives
$\|v-v_0\|_2\le 2(1+B/\sqrt2)s/\sqrt{4\pi}$ after substitution.
This gives a smooth opposite estimate for all sufficiently small
positive $\epsilon$, also obtained for fixed witnesses in
[physical_coercivity_uniform](../mass_gap_native_p_smooth_floor_20261228/NativeMagneticActualCoercivity947.lean).
It is optional in the count. [Transfer](overlap_magnetic_transfer_dec28.md)
uses (1) for an alternative smooth test. The
[finite complement proof](overlap_magnetic_orbits_dec28.md)
uses the discrete orbits directly. The
[opposite bound](overlap_magnetic_opposite_dec28.md) on the
perturbed grid follows directly from two charged readings.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
