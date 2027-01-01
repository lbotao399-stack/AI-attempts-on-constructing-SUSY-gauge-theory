# Keeping the double Ward contact away from the second source

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Same tree and conventions as [the kernel comparison](index-contact.md).
Independent review pending.

A uniform mass derivative sees the diagonal. We localize the comparison
to two disjoint physical windows. The deterministic statement in §1 needs
only the collar. The passage in §§2–3 uses the cited conditional estimates
of the massless construction.

## 1. A weighted inequality with a buffer

Let $a$ denote the spacing. Take real smooth $u$, $f=u^2$, and
$0\le h\le1$ identically one on a fixed neighborhood of the support of $u$.
Use samples on a fixed physical torus. Write $L(f)=M_{A(f)}$ as before.
On $K$ in the notation of the kernel comparison,
\[
 c_- f-Ca^2 h-C e^{-c/a}1
 \ \le\ A(f)\ \le\
 c_+ f+Ca^2 h+C e^{-c/a}1,\qquad
 c_-=1-\frac{1-1/\sqrt2}{4}-\frac1{60},\quad c_+=1+\frac1{60}.     \tag{1}
\]
All entries are compressed. Constants may depend on the fixed test and
buffer. The statement is uniform in the permitted links.

First the ideal part of $A(f)$ in §3 there is $\{f,1-W/4\}/2$.
Indeed the weight attaches to one end of each directed bond, and taking
the alternating coefficient of the two odd variables averages the two
ends. For the error $E(f)$ in the clover derivative use
$2|\psi_x||\psi_y|\le|\psi_x|^2+|\psi_y|^2$ on each displaced term
of (4) there. With $P$ the scalar nearest-neighbor average this yields
\[
 |\langle\psi,E(f)\psi\rangle|
 \le \epsilon\langle\psi,(f+P f)\psi\rangle
 \le 2\epsilon\langle\psi,f\psi\rangle+C a^2\langle\psi,h\psi\rangle .
\]
Indeed $P f-f$ uses central second differences and is supported inside
the buffer.

For the upper bound apply
\[
 \{f,B\}/2=u B u+\tfrac12[u,[u,B]]                              \tag{2}
\]
to $B=W\ge0$. Its double commutator has a factor $(u_x-u_y)^2$
on each nearest-neighbor bond, giving an error bounded as above.
For the lower bound use that $\psi$ has **definite chirality**.
Then $H\psi=-\Gamma|_{\psi}\,|H|\psi$, where $\Gamma|_{\psi}=-1$
denotes the eigenvalue. The anti-Hermitian Clifford difference in
$H_0=\Gamma H$ flips chirality. Hence
\[
 \operatorname{Re}\langle f\psi,(1-W)\psi\rangle
       =\operatorname{Re}\langle f\psi,|H|\psi\rangle .
\]
Apply (2) with $B=|H|\ge1/\sqrt2$. Its kernel decays exponentially
in lattice distance. Indeed expand
$13\sqrt{1-(1-H^2/169)}$ by the binomial series. Its argument
$1-H^2/169$ has norm at most $1-1/338$ and range two, so the tail
from degree $m$ is at most $C(1-1/338)^m$. Truncation proves the decay.
On pairs closer than half the buffer width the double commutator has
both endpoints in the region $h=1$ whenever nonzero. The row and column
sums of its norm there are bounded by $Ca^2$, using the squared
Lipschitz difference and the second moment of the exponential. The
remaining sums are at most $C e^{-c/a}$, with a smaller exponent.
This proves (1) by the Schur bound.

## 2. Cost of using the uniform pair only in an exponential error

Define the positive finite quantity
\[
 F_a(v,g)=z_N^2 \int \rho_{-1} M(v)M(g)
\]
for nonnegative profiles, where $z_N$ is the moving pure source coefficient
of [the charged target §1](../overlap_adjoint_20261205/overlap_np_charged_saturation_continuum_target_dec26.md).
Dependence on the fixed physical period is suppressed. Here and below
$\rho_{-1}$ includes all link weights and the **original** denominator.
Use the original fixed-ratio schedule $a=(n_0 L^N)^{-1}$.
Under [Hierarchy, item 3](../overlap_adjoint_20261205/overlap_antiperiodic_hierarchy_dec25.md)
and the running and matching estimates used in that target,
\[
                  F_a(1,1)\le C_d(1+a^{-4}).                        \tag{3}
\]
The wasteful exponent is sufficient. This does not assert convergence of
a susceptibility.

To see it, use two independent square-zero even labels, each with reference
vector $G_N v_-$ and constant profile one. These vectors are uniformly
bounded by [Running witness (2)](../overlap_adjoint_20261205/overlap_running_witness_dec25.md).
By [Matching (1)](../overlap_adjoint_20261205/overlap_current_comparison_matching_dec26.md)
their fine coefficients are precisely the calibrated pure negative marks.
Use centered letters and remove all their mutual fine contacts as prescribed
in [Insertions §1](../overlap_adjoint_20261205/overlap_division_insertions_dec24.md).
The centered degree-four word is supported on $\nu=-4$ by (1) of
[the signed calculation](signed-charge.md). In this sector centering
deletions have insufficient degree, so its expectation is $F_a(1,1)$.

Compute the mixed coefficient of the logarithm of the normalized
generating polynomial. Each one-label bilinear has expectation zero.
The additional degree-two nonscalar insertion in the exponent of
[Collision §2](../overlap_adjoint_20261205/overlap_division_collision_dec24.md)
is a **single** centered color-contracted pair per site with numerical
coefficients. Its expectation vanishes termwise by charge or by the
absence of a fixed neutral vector under pair flips, as in Matching after
(1). This uses the integrated unmarked law, even if the coefficients
vary from site to site. The linear scalar subtraction disappears in the
mixed logarithmic coefficient. Consequently the mixed coefficient is
$F_a(1,1)$ minus the accumulated degree-two scalar subtraction.

The mixed coefficient of the subtracted logarithm is bounded at fixed
period by [Scalar (7)](../overlap_adjoint_20261205/overlap_division_scalar_dec24.md).
Indeed the constant is one, and the mixed coefficient only uses the first
and second coefficients. For the removed scalar apply Scalar (2) at each
root with the radii of Collision (1), taking both label fractions $1/2$.
For constant profiles every positive derivative in the Taylor subtraction
is zero. Short supports therefore cost at most the full scalar norm and
long supports have no subtraction. The sum is bounded by
\[
 C_d\sum_{s<N} a_s^{-4}L^{-2\alpha s-\gamma s}
 \le C'_d a^{-4},\qquad \alpha=2/5,\quad\gamma=1/25 .
\]
This proves (3). The box for the tests can contain the fixed torus.
There is no uniform-in-period use of the terminal bound.

## 3. The separated estimate

Choose $g\ge0$ smooth with support separated from that of $u$ and choose
the buffer $h$ still separated from $g$. Let
$T_a(f,g)=z_N^2\int \rho_{-1} L(f)M(g)$.
By the mixed determinant inequality, (1) gives at every fine mesh
\[
 c_- F_a(f,g)-e_a\ \le\ T_a(f,g)\ \le\ c_+F_a(f,g)+e_a,\qquad
 e_a=C a^2 F_a(h,g)+C e^{-c/a}\|g\|_\infty F_a(1,1).              \tag{4}
\]
In the selected massless comparison, the separated term stays bounded
at each fixed period. By (3) the other term vanishes as well. Thus if
the pure pair has selected limit $F(f,g)$, the ordered lower and upper
limits of the contact lie between $c_-F(f,g)$ and $c_+F(f,g)$. First
remove the cutoff and only then take the selected period limit.
The constants $c_\pm$ are independent of either operation. In particular
vanishing of the separated pair is equivalent to vanishing of this
normalized bare contact, and a strictly positive lower limit of either
forces one for the other. No limit of the ratio is assumed.

The identification $F(f,g)=\xi\int f\int g$ additionally uses the
chiral alignment, normalization and vacuum Ward identities of the
selected physical fields. This comparison has no finite-torus vacuum
Ward premise. The quantitative lower bound is relative and cannot
by itself exclude $F=0$.
