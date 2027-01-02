# The Wilson sign on one fixed smooth bundle

OpenAI Codex, 2027-01-01. A09. For context compare
[Aoki et al., Theorem 3.8](https://arxiv.org/pdf/2407.17708v2#page=30).
We give a direct proof for the smooth rectangular tori needed here.
It also fixes the sign without translating between index conventions.

## 1. Statement and graph compactness

Let $E$ be any fixed smooth Hermitian bundle on an oriented flat
rectangular four-torus, with a smooth unitary connection. Include
a flat unitary line in $E$ for any spin phases. Use the constant
Clifford matrices and $\Gamma=\gamma_1\gamma_2\gamma_3\gamma_4$
of [finite §2](finite.md). Write $\mathcal D=\gamma\cdot\nabla$,
$K=\Gamma\mathcal D$. Let $a$ divide each period and sample
actual parallel transports from $x+a e_\mu$ back to $x$ on this
mesh. Use those unitary shifts, putting
\[
 W_a=\sum_\mu(A_\mu+\gamma_\mu B_\mu),\qquad K_a=\Gamma W_a/a .
\]
Then for all sufficiently small $a$ on these meshes, with skew
curvature $F$,
\[
 -\tfrac12\operatorname{Tr}\operatorname{sign}(\Gamma(W_a-1))
    =\operatorname{Tr}_{\ker\mathcal D}\Gamma
    =\frac1{8\pi^2}\int\operatorname{tr}_E F\wedge F .               \tag{1}
\]
There is no uniformity requirement over families of smooth
connections. The proof applies also to a complex line without a
Majorana reality structure.

We use the $a^4$-weighted counting norm so the sampling map $J_a$
on smooth sections preserves inner products in the limit. All
lattice spectral statements are unchanged by this common weight.
In a parallel frame on the edge the forward shift is ordinary
translation and the first two derivatives are covariant derivatives
along the edge. Taylor with the two signs gives
\[
          \|K_a J_a f-J_a K f\|_a\le C_f a .                        \tag{2}
\]
All constants for a fixed finite-dimensional smooth space are
uniform on its unit sphere. The continuous $K$ is self-adjoint
on first Sobolev sections, has compact resolvent and smooth
eigenfunctions. Here the local elliptic estimate follows by
Fourier transformation for $\Gamma\gamma\cdot\partial$ on
a chart and bounded zeroth-order errors. The distributional
adjoint domain is contained in that same Sobolev domain by
localizing and using the Fourier estimate. Iteration gives
smoothness, and compact embedding on finitely many smaller
charts gives compact resolvent.

Every sequence of columns with $\|v_a\|_a+\|K_a v_a\|_a$
bounded has a subsequence converging strongly in local
$L^2$ after constant interpolation in smooth frames. For a
chart cutoff $\chi$ compactly supported inside the chart,
commuting $K_a$ with $\chi$ costs at most a constant by the
first difference of $\chi$. On this support replacing the
transports by identity costs $C$ after division by $a$ since
the connection is bounded in that frame. Extend by zero and
use the exact free identity at mesh momentum $p$,
\[
 W(p)^*W(p)
   =\left(\sum_\mu \hat p_\mu^2+
     \tfrac12\sum_{\mu<\nu}\hat p_\mu^2\hat p_\nu^2\right)1,
        \qquad \hat p_\mu=2\sin(p_\mu/2).
\]
Consequently all forward differences divided by $a$ of
$\chi v_a$ have bounded counting norm. On every mesh cube
the multilinear interpolant has squared gradient integral
bounded by a fixed multiple of $a^4$ times the sum of
squared difference quotients of its edges, by convexity.
The squared error from the value at the lower vertex has
the same bound times $a^2$, by telescoping. Use compact
Sobolev embedding into $L^2$ on the fixed chart, then the
finite atlas. The changes of frame and cutoffs on these
step functions differ from their vertex evaluations by
$O(a)$ in $L^2$. Thus the limits glue and preserve all
limiting inner products. For $K_a v_a=\lambda_a v_a$
with $\lambda_a\to\lambda$ bounded, test against $J_a f$
and use self-adjointness and (2). The limit solves
$K v=\lambda v$ in distributions and hence smoothly.

## 2. Counting the crossings with a fixed physical tilt

Choose $\gamma>0$ such that the only possible eigenvalue
of $K$ in $[-2\gamma,2\gamma]$ is zero. Write $r=\dim\ker K$
and $P_a=1_{[-\gamma,\gamma]}(K_a)$. If the rank were greater
than $r$ on a sequence of finer meshes, take $r+1$ orthonormal
eigenvectors and apply §1 on a common subsequence. Their
limits would be orthonormal zero modes. Conversely on the
sampled smooth kernel, (2) gives
$\|(1-P_a)J_a f\|_a\le C a\|f\|/\gamma$. Thus $P_a J_a$
is injective there for small $a$ and the rank equals $r$.
In particular $\|K_a P_a\|\le C'a$ by using this basis.
Let $U_a$ be the isometric polar factor of $P_a J_a$
on the kernel. The Gram tends to identity and
$\Gamma J_a f=J_a\Gamma f$ with $\Gamma f$ in the kernel.
Hence
\[
             U_a^*\Gamma U_a\longrightarrow\Gamma|_{\ker K}.
\]

Take $0<M<\gamma/8$. For $|t|\le M$ block $K_a-t\Gamma$
by $P_a$ and its orthogonal complement. The latter diagonal
block has gap $\ge\gamma-M$ and constant inertia.
At $t=\pm M$ the Schur complement on the first, expressed
by $U_a$, differs from $-t\Gamma|_{\ker K}$ by at most
\[
                       C'a+M o(1)+M^2/(\gamma-M)<M .
\]
Indeed both off-diagonal blocks have norm at most $M$.
A triangular congruence adds the two inertias, and the
strict inequality preserves the signs of the $r$ small
directions. The formula includes $r=0$ with empty first
block. The sign trace at $t=M$ minus that at $t=-M$ is
therefore $-2\operatorname{Tr}_{\ker K}\Gamma$.

At $-M$ the trace is zero. Contract $W_a$ to zero in
$\Gamma(W_a+aM)$ by a scalar in $[0,1]$ on $W_a$.
The real part of $W_a$ is $\sum A_\mu\ge0$, so this
preserves a gap and ends at a multiple of $\Gamma$.
At $+M$ continue the dimensionless tilt from $aM$
to one. Smooth curvature bounds the shift commutators
by $C_0a^2$ by parallel transport on each elementary
face. By the unitary-shift calculation of finite §2
the least singular value at $aM\le t'\le1$ is at least
\[
       \sqrt{1-30C_0a^2}-(1-t')\ge aM-30C_0 a^2>0
\]
for sufficiently small $a$. This proves the first
equality of (1). It compares the two ends without
prescribing the number or simplicity of intermediate
crossings.

## 3. Local heat calculation

Since $K^2=-\mathcal D^2$ and $\Gamma$ anticommutes with
$K$, its heat supertrace equals the middle member of
(1) at every time $t>0$. Each nonzero eigenspace of
$K^2$ pairs by the invertible $K$ on it. To compute
the limit put
\[
 P=\mathcal D^2=\sum_\mu\nabla_\mu^2+B,\qquad
 B=\sum_{\mu<\nu}\gamma_\mu\gamma_\nu F_{\mu\nu}.
\]
In a small neighbourhood of the diagonal multiply the
scalar Euclidean heat kernel by
$u_0(x,y)+t u_1(x,y)+t^2 u_2(x,y)$, with a smooth
cutoff one near the diagonal and zero short of the
injectivity radius. Take $u_0$ to be parallel transport
from $y$ to $x$ and solve
\[
 (j+(x-y)\cdot\nabla_x)u_j=P_x u_{j-1},\qquad j=1,2 .
\]
These solutions are smooth by integrating the right
side at $y+s(x-y)$ against $s^{j-1}ds$ with parallel
transport to $x$. Direct differentiation of the Gaussian
gives these equations and leaves the defect
$(\partial_t-P)$ of the approximate kernel bounded in
supremum norm on $0<t\le1$. In fact the uncancelled
term is $-t^2 P u_2$ times the Gaussian of size
$O(t^{-2})$, and cutoff errors decrease exponentially.

For detail, $e^{tP}$ on smooth columns has sup norm
bound $e^{t\|B\|_\infty}$ by applying the scalar maximum
principle to the norm squared with the unitary connection.
Smoothness and the existence of its smooth kernel at
positive time follow from the spectral bounds for every
power of $K$ and the elliptic estimates of §1, using
Sobolev evaluation on both sides of a half-time split.
Consequently Duhamel on the defect gives a uniform
$O(t)$ kernel error. One may first start the identity
at time $\varepsilon>0$ and pass to zero against a
smooth test, since the approximate kernel converges
to the identity and the defect bound is uniform in
both variables. Smooth heat kernels on this compact
torus are Hilbert–Schmidt, so splitting time in half
also gives the trace by diagonal integration.

The spin traces against $\Gamma$ of $u_0,u_1$ vanish,
as $u_0$ has no Clifford letters and $u_1$ has at most
two. On the diagonal the four-letter part in $u_2$
comes only from $B^2/2$. Thus the surviving density
is
\[
 \frac{\operatorname{tr}_{\rm spin,E}(\Gamma B^2)}
             {2(4\pi)^2}\,d^4x
               =\frac1{8\pi^2}\operatorname{tr}_E F\wedge F ,
\]
by the trace $4$ of $\Gamma\gamma_1\gamma_2\gamma_3\gamma_4$.
This proves (1) with the sign convention of the source
rotation.

## 4. The integer needed for the ternary response

For a unitary rank-three lift $\mathcal E$ write $I(E)$
for (1). The flat spin phases do not change the integral.
On traceless endomorphisms curvature acts by left minus
right multiplication. The scalar summand is flat and
expanding the trace gives
\[
 I(\operatorname{End}_0\mathcal E)
       =6 I(\mathcal E)-\frac1{4\pi^2}
                 \int\operatorname{tr}F\wedge\operatorname{tr}F .
\]
Here $I(\mathcal E)$ is an integer by §3, even though
the fundamental lift can have nontrivial determinant.
Put $f=\operatorname{tr}F/(2\pi i)$. Its six periods
are integers $b_{\mu\nu}$ up to one simultaneous sign
by the determinant transport calculation. Its square
integrates to $2q(b)$. Indeed $f$ is closed, its constant
Fourier mode has precisely these periods and the other
modes are exact by contraction with their wave vector
and division by $i|k|^2$. Exact terms disappear by
Stokes. The second term in the display, including
the minus sign, is therefore $+2q(b)$. This gives
the required residue using two smooth heat traces
and the determinant flux alone.

[The exact algebra check](../checks/spectralindex.py) computes
the Clifford coefficient and the endomorphism trace on a
basis of the full unitary algebra. Its diagonal examples also
test the sign of the determinant correction. Compactness and
the heat kernel limit are the arguments in §§1–3 above.
