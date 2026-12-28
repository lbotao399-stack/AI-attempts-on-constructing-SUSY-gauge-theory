# One localized trial and the full critical action

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · PR #1093 · 28 December 2026 UTC

Li Botao, operator. OpenAI Codex GPT-6 /root. Task overlap-adjoint-20261205.
D01.2 for Xu U1, original adjoint overlap. Input a65a29e240a7e919482312feeac0beff57439f76.
Research in this directory. No grade change.

The [action estimate](gap_overlap_action_dec28.md), here called **Action**,
gives a Wilson cost above $7.31$ for opposite chiral trials.
The problem is that a small eigenvalue detected by a *single*
localized trial need not supply any localized partner at that cutoff.
Here one can obtain the critical cost for a single trial by taking
a limit only on the part of the proof where a partner is needed.

## 1. Local exclusion

Keep the definitions and original collar of Action. For a cube $B_R$
of maximum radius $R$ in fine units use its fixed enlargement $B_{3R}$
and count the elementary faces meeting the enlargement, once each,
in the unscaled fundamental Wilson action $S(B_{3R})$. Take periods
at least $10R+10$, so this enlarged set lifts without wrapping.
For sufficiently large $R$ there is a **uniform** $c>0$ such that
$$
 S(B_{3R})\le 7.30,\quad \operatorname{supp}\psi\subset B_R
 \quad\Longrightarrow\quad
 \|D\psi\|_2^2\ge c\|\psi\|_4^2 .                              \tag{1}
$$
The left norm uses the full half-overlap operator, including output
outside the cube. There is no restriction on links outside the larger
cube beyond the original admitted collar. Antiperiodic signs may be
moved off the patch by an isometric change of spin frame. It suffices
to take a chiral spinor since $D^*D=(D+D^*)/2$ commutes with $\Gamma$
and $\|\psi\|_4^2\le\sum_\sigma\|\psi_\sigma\|_4^2$.

This is a dimensionless local critical Sobolev estimate. It does not
give a volume-independent bottom of the energy spectrum or assert
invertibility for every admitted field.

### Inputs from the scoped archive

At 45ccfa786fcd52f26c6ec7d658556273c7a2aee5 the following proofs and their stated
qualifications are used. The references are to PR #1070, OpenAI Dot
and the indicated internal AI reviews. Sections 2–3 spell out the
consequences needed here. Sections 4–5 give a direct proof for
diffuse trials with bounded total action on the enlarged cube.

| Short reference | Git blob | Scope |
|---|---|---|
| [Exterior §§1–3, 5](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/45ccfa786fcd52f26c6ec7d658556273c7a2aee5/n1/research/overlap_adjoint_20261205/map134_scoped_research_snapshot_dec27/D01-finite-action-lattice-exterior-l4-gauge-projection-interpolation-dec27.md) | fb3a06458606ac559666d030ef0ec8aab1c3d303 | smooth interpolation and exterior gauge |
| [Exterior review](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/45ccfa786fcd52f26c6ec7d658556273c7a2aee5/n1/research/overlap_adjoint_20261205/map134_scoped_research_snapshot_dec27/D01-finite-action-lattice-exterior-l4-gauge-interpolation-independent-945-audit-dec27.md) | 463fe592e5afb7504d6d40ad53562e1162286279 | exact edge transfer |
| [Digit §§1–3 and repair](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/45ccfa786fcd52f26c6ec7d658556273c7a2aee5/n1/research/overlap_adjoint_20261205/map134_scoped_research_snapshot_dec27/D01-overlap-digit-refinement-exact-index-homotopy-dec27-final.md) | 1d2216b01fb59d627b77f180a146f3862ec35e4a | adjoint shift homotopy |
| [Refinement §§1–5](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/45ccfa786fcd52f26c6ec7d658556273c7a2aee5/n1/research/overlap_adjoint_20261205/map134_scoped_research_snapshot_dec27/D01-geodesic-refinement-sharp-action-and-low-action-index-zero-dec27.md) | 4c8bfac0c1498da1ee7cb009fb347c328453ff2d | finite-torus low-action index |
| [Refinement review](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/45ccfa786fcd52f26c6ec7d658556273c7a2aee5/n1/research/overlap_adjoint_20261205/map134_scoped_research_snapshot_dec27/D01-geodesic-refinement-sharp-action-and-low-action-index-zero-independent-945-audit-dec27.md) | ed0d7e72065c4ed7b00a645965eb2f6f1fe08b0e | smooth endpoint weights |
| [Core §§1–3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/45ccfa786fcd52f26c6ec7d658556273c7a2aee5/n1/research/overlap_adjoint_20261205/map134_scoped_research_snapshot_dec27/D01-hard-core-residual-infinite-lattice-zero-mode-compactness-dec27.md) | abc404e2b6cff6aad0c3dcea37da7ec6dc2ede02 | lattice compactness and relative index |
| [Partner preamble and §§1–2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/45ccfa786fcd52f26c6ec7d658556273c7a2aee5/n1/research/overlap_adjoint_20261205/map134_scoped_research_snapshot_dec27/D01-hard-core-opposite-chiral-pair-weighted-localization-dec27.md) | 1eae55aa151ef78f55750f37a76d41f344504be1 | integrability of opposite solutions |
| [Refined Kato §§1–8](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/45ccfa786fcd52f26c6ec7d658556273c7a2aee5/n1/research/overlap_adjoint_20261205/map134_scoped_research_snapshot_dec27/D01-two-chiral-core-refined-Kato-action-budget-target-dec27.md) | 7e4fb4aca53feb8c4ef3822eee1be532c05717ce | radial bound and spinor interpolation |

The unit in Refinement is the quaternionic angle
$\theta_p=|F_p|/2$ of Action. Both use $1-\cos\theta_p$.
We need no statement equating the overlap index to the Chern
number of an arbitrary raw field.

## 2. Excluding a nonzero infinite-lattice solution

Let $U$ on $\mathbb Z^4$ obey the same cap and have total Wilson
action at most $7.30$. A nonzero chiral $\ell^4$ solution of
$D u=0$ would furnish an **opposite chiral solution** as follows.

1. **Exterior gauge.** Exterior §§1–3 interpolate these very
   transports by a smooth quaternionic line connection. The
   cube-root projection uses a quaternionic rank-one comparison
   with norm error at most $12/120$. On an edge there are just two
   active roots and the interpolated parallel transport is the
   given link. In each cube the curvature and any fixed number
   of covariant derivatives are bounded by a constant times the
   maximum incident plaquette chord, by comparison in a root frame
   with the flat connection and the uniform projection gap.
   Thus all these quantities are in $L^2$, and the curvature is
   bounded. In applying
   [Oh–Tataru, Theorem 1.5, p. 8, (1.7)](https://arxiv.org/abs/1709.08604v2),
   the dimension is four, the compact structure group is $SU(2)$,
   and the connection is smooth on $\mathbb R^4$. The curvature
   bound supplies a positive inner radius, integrability a finite
   outer radius. The derivative clause applies at $p=2$ for every
   order. Removing the pure gauge at infinity gives a smooth exterior
   potential in $L^4$ by homogeneous Sobolev embedding.
   As in Exterior §3, integrate over one common translation of
   the grid and apply Jensen on its unit edges. For some translation
   the fourth powers of deviations of the exterior transports from
   the identity are summable. Comparing to the original grid by the
   bounded spanning strips adds a summable fourth-power error by the
   local curvature bound. This gives a vertex gauge for the original
   links with deviations in $\ell^4$ after any finite core is filled.
   It does not require restricting a general $L^4$ function to fixed
   lines.

2. **Relative index.** Write $D_0$ for the free operator and
   $\mathcal X$ for the completion of finite spinors in the norm
   $\|D_0 u\|_2$. Its square is comparable to the scalar gradient
   energy by the free symbol with its sole simple massless point.
   Action (3) implies $\mathcal X\hookrightarrow\ell^4$ and
   $D_0:\mathcal X\to\ell^2$ is onto by density since $D_0^*$ has
   no $\ell^2$ kernel. For the free inverse $G_0$ we have
   $\ell^2\to\ell^4$, and $\ell^{4/3}\to\ell^2$ by duality and
   $D_0^*=\Gamma D_0\Gamma$. These inverses agree on the common
   domain by uniqueness among $\ell^4$ solutions of a free equation.
   Indeed a homogeneous solution has Fourier distribution supported
   at zero, hence is polynomial and vanishes.

   The resolvent identity on a common gapped contour for the
   Hermitian Wilson operators expresses $D-D_0$ as contour
   integrals with a finite-range coefficient difference in $\ell^4$
   between exponentially local factors. Split the coefficient into
   a fixed core and a small tail, giving $V_c+V_e$.
   The core maps $\ell^4$ to $\ell^{4/3}$. The tail is arbitrarily
   small both $\ell^4\to\ell^2$ and $\ell^2\to\ell^{4/3}$.
   Hence $u=-(1+G_0V_e)^{-1}G_0 V_c u$ belongs to $\ell^2$,
   by the same Neumann series on both spaces. The common contour
   requires gaps at the two endpoints only. Truncating the
   coefficient and approximating the integral also give compactness
   $\mathcal X\to\ell^2$ for $D-D_0$.

   Put $P=(I+\operatorname{sign}(\Gamma X))/2$, with $P_0$
   the corresponding free projection. Then $D=\Gamma P+P_-$,
   $DP=P_+P$, where $P_\pm=(I\pm\Gamma)/2$.
   The difference $P-P_0$ is compact $\mathcal X\to\ell^2$,
   hence compact on $\mathcal X$. The free projection is bounded
   there by the spin-scalar free $D_0^*D_0$. By Core §2,
   $P:P_0\mathcal X\to P\mathcal X$ is Fredholm with parametrix
   $P_0$. Composing with $D:P\mathcal X\to\ell^2_+$ gives
   the free isomorphism modulo compact operators. The kernel of
   this last $D$ consists of the minus solutions, the cokernel
   of the plus solutions by testing on projections of finite
   spinors. Both have just been identified with $\ell^2$ kernels.
   Thus their dimension difference is the negative of the
   projection index.

3. **Reduction to the finite index.** Use the exterior gauge to
   truncate link logarithms radially between radii $R$ and $2R$,
   retaining all interior links. The homotopy is uniformly small
   on links in the tail, has the Wilson gap for large $R$, and is
   continuous in $\ell^4$ deviations. The projection index is
   unchanged. The transition curvature has vanishing $\ell^2$
   norm by the original tail, the term
   $\|\nabla\chi_R\|_4\|\log U\|_{4,\rm tail}$ with
   $\|\nabla\chi_R\|_4=O(1)$, and the quadratic error in the link
   tail. Interior faces are unchanged, the transition lies strictly
   inside the collar eventually and the action tends to the original
   one. For a finite perturbation $P-P_0$ is trace class by the
   same contour identity. Its relative trace computes the projection
   index up to sign. The intersection spaces for $\mathcal X$ and
   $\ell^2$ agree since $P-P_0$ maps $\mathcal X$ to $\ell^2$.
   Equivalently, for a compact difference the index is determined by
   the generalized eigenspaces at $\pm1$ of the difference, which
   lie in $\ell^2$ and are semisimple there. See Core §3.
   Embed the truncation in large tori with the original spin signs.
   The trace differences converge by exponential decay away from
   the finite perturbation, and integer convergence is eventual
   equality. Their actions are eventually $<7.5$.

4. **Zero index.** Apply Refinement §§1–5 with the two binding
   repairs in the table. The geodesic refinement keeps every
   intermediate adjoint cap below $0.019$, where Digit uses the
   average of **both** orientations of the transverse differences.
   The fundamental starting angle is at most $0.008334$.
   The maximum decreases by a factor $0.3$ per four-axis cycle,
   and for initial action below $7.5$ the angular energy on completed
   cycles is below $20.61$. Use smooth flat-endpoint weights
   $\omega=\sin^2\theta$ with $\int_0^1(\omega')^2\le1.01$ as
   specified in the review. The tensor linear interpolation and the
   quadratic remainder on sufficiently fine cells give a connection
   with energy below $1.02^2(20.61)<4\pi^2$. Its second Chern
   number vanishes, so the bundle over the four-torus is trivial.
   Refinement §5 compares all further samplings of that one fixed
   interpolation with the digit homotopy. In a smooth global
   trivialization the links are uniformly close to the identity
   eventually, and contraction preserves the Wilson gap.
   Consequently the original finite index is zero, as is the
   relative index above.

The plus and minus kernel dimensions are equal. A solution as
postulated therefore gives nonzero $\ell^2$ solutions of both
chiralities. Truncate each by finite coordinate cubes tending to the
whole lattice. Their residuals tend to zero in $\ell^2$ by boundedness
of $D$, and each fourth norm has a positive limit. Apply Action (1)
with $t=0$ to these two trials on $\mathbb Z^4$. Their union costs
more than $7.31$, contradicting total action at most $7.30$. Thus
**there is no such nonzero solution**, including accidental pairs of
index zero. This last step is where the joint action estimate is
essential.

## 3. What an escaping sequence must satisfy

If (1) fails along $R\to\infty$, take a sequence of one chirality
with $\|\psi\|_4=1$ and $\|D\psi\|_2\to0$. We suppress its index.
If $\sup_x|\psi_x|$ does not go to zero, recenter on a subsequence of
sites with norm bounded below. Every fixed cube about these sites is
eventually in the action region. Compactness of $SU(2)$ and a
diagonal extraction give limiting links and a nonzero spinor with
$\ell^4$ norm at most one. The limiting field has action at most
$7.30$ by exhaustion. The uniform Wilson gap and polynomial approximation
of the sign on the gapped spectrum give pointwise kernel convergence.
The exponential row tails, uniform by finite range and the same gap,
permit passage to the limit against $\psi$ by Hölder. This contradicts
§2. Thus
$$
 \|\psi\|_\infty\longrightarrow0,\qquad
 w=\langle\psi,W\psi\rangle=O(1).
$$
The energy bound follows from Action (7)–(8) with all incident
faces and bounded $\|F\|_2$. Also $\|\psi\|_2=O(R)$ by support.

Call a finite product of shifts and fixed spin matrices containing
an elementary shift commutator a curvature term. In the next estimates
the commutator may have either orientation. Any fixed sum of these
terms sends $\psi$ to $o(1)$ in $\ell^2$. The proof uses
$\|\psi\|_\infty=o(1)$ and the bounded sum of squared plaquette chords.
The same is true after first acting on $\psi$ by any family of
uniformly exponentially local operators, with any fixed decay rate
and prefactor. Such operators preserve the small maximum norm, and
the contribution outside the enlarged patch is $O(R e^{-cR})$ in
$\ell^2$ by the row and column tail estimates.

## 4. Second differences without a spectral cutoff in $W$

Here is a shorter proof of the diffuse estimates that does not
require approximating $B$ across holes in the set of hard faces.
All estimates refer to this sequence. In the anticommutator
calculation of Action §3 retain the commutator terms as operators.
For each plane and sign pair put
$$
 J_{\mu\nu}^{st}=
 -[C_\nu,C_\mu]^*[C_\nu,C_\mu]/8+
 \tfrac12\operatorname{Re}\big(C_\nu^*
              [C_\nu,C_\mu^*] C_\mu\big),
$$
where $\operatorname{Re}T=(T+T^*)/2$ and $C_\mu=T_\mu^s-I$,
$C_\nu=T_\nu^t-I$. With
$J=E_s+E_o+\sum_{\mu<\nu}\mathrm{av}_{s,t}J_{\mu\nu}^{st}$,
the same complete square gives $B^2\ge I+J$, $J\ge-0.501 I$ and
$$
             B\ge I+J/2-0.172 J^2 .
$$
In contrast to using a constant kinetic loss, $J$ is a sum of
curvature terms. In particular $\|J\psi\|_2=o(1)$.
The plane corrections have expectation $o(1)$ since
$\|C_\mu\psi\|_2=O(1)$ and the commutators applied to a bounded
shift combination of $\psi$ tend to zero in $\ell^2$.

Write $B_e=(B+\Gamma B\Gamma)/2$, $Y=W+B_e-I$.
The exact identity $X^*+B=B(I+(XB^{-1})^*)$ gives
$\|Y\psi\|_2=o(1)$ by taking the component of the same chirality.
Moreover $[W,B^2]$ is a sum of curvature terms because $W$
commutes with every spin matrix and the elementary shifts commute
modulo those terms. Also $B^2-\Gamma B^2\Gamma=2[W,A]$ is such
a sum. A fixed contour for the positive square root on the
uniformly gapped interval expresses $[W,B]$ and $B-\Gamma B\Gamma$
by placing these terms between two resolvents. Those resolvents
are uniformly exponentially local. For example, conjugation by
$e^{\alpha\operatorname{dist}(\cdot,y)}$ changes the finite-range
operator by $O(\alpha)$ uniformly in the site $y$, so a small
$\alpha$ suffices on the whole contour by a Neumann series.
Section 3 and the opposite chirality in the identity give
$$
 \|[W,B_e]\psi\|_2=o(1),\qquad \|A\psi\|_2=o(1).
$$
Set $\phi=W\psi$. Then $\|\phi\|_2^2\le8w$, $Y\phi=o(1)$ in
$\ell^2$, and $J\phi=o(1)$ there. The preceding form lower bound
on $B$ on the chiral vector $\phi$ implies
$\langle\phi,W\phi\rangle=o(1)$ by positivity. Thus
$$
 \|W\psi\|_2^2\le
       \sqrt{w\langle\phi,W\phi\rangle}=o(1).
$$
For $d_\mu=T_\mu-I$, summation by parts now gives
$$
 \sum_{\mu,\nu}\|d_\nu d_\mu\psi\|_2^2
 =4\|W\psi\|_2^2+
    2\operatorname{Re}\sum_\mu
       \langle d_\mu\psi,[W,d_\mu]\psi\rangle=o(1).
$$
Also $d_\mu=S_\mu-W_\mu$ and
$2W_\mu=-T_\mu^* d_\mu^2$, whence
$\|\sum_\mu\gamma_\mu d_\mu\psi\|_2=o(1)$.

Finally the first spin expectation can be taken at the initial
site to leading order. The Lie remainder in Action §4 is
$O(M)=o(1)$ since $\sum m=O(1)$ locally. The replacement of a
diagonal transport by the identity in the leading term costs
$O(\sqrt M\sqrt N)=o(1)$ by (4) of Action. Using the chiral
spin bound there, the zero odd expectation and the form bound
with $J$ in place of $E$ gives
$$
 w\le \sqrt{2/3}\left(\sum_{p\ {\rm incident}} |F_p|^2
                   \right)^{1/2}+o(1)
 \le\sqrt{2/3}\sqrt{8(7.30)/(1-f^2/48)}+o(1)<6.25
                                                              \tag{2}
$$
eventually. The unscaled action conversion uses $f=0.016667$.

## 5. Sharp radial estimate in the diffuse case

We include the interpolation to make the normalization and the treatment
of nodes explicit. Use a smooth nonnegative partition of unity
$w_r(z)$ on $\mathbb R^4$ by integer translates of fixed bounded
support. Such translates are obtained by dividing a compact bump
positive on the unit cube and a neighbourhood by the sum of its
translates. The supports have bounded overlap. For each root $r$
take the multilinear interpolation $\Psi_r$ of vertex spinors in
its patch transported to $r$ along fixed coordinate paths. Use the
same path for a shared vertex on both sides of a cube face. Extend
the original spinor by zero in the lift. Put
$$
                v=\sum_r w_r |\Psi_r|.
$$
It is compactly supported, piecewise Lipschitz and nonnegative.

Here are the error estimates in this interpolation. Comparing two
paths of bounded length with the same endpoints in a bounded patch
requires only a bounded number of elementary swaps and cancellations.
A change of transport applied to a vertex spinor is bounded by a
fixed sum of nearby plaquette chords times that vertex norm.
Its squared sum over cells and active roots is $o(1)$ by §3
and bounded multiplicity. In particular any two interpolants on a
cell agree up to a common unitary transport with this $L^2$ error.
It follows from $\sum\nabla w_r=0$ that
$\|\sum(\nabla w_r)|\Psi_r|\|_2=o(1)$.
The interpolant in an individual patch differs from the lower
vertex transported to its root by a sum of first differences and
the same errors. The first differences have bounded $\ell^2$ norm
and vanishing maximum, hence vanishing $\ell^4$ norm. All path errors
also have vanishing fourth norm by the bounded-cell estimates above.
This proves $\|v\|_4=1+o(1)$.

On each cube $\partial_\mu\Psi_r$ is the barycentric average over
the eight parallel edges. Up to the preceding error their differences
are transports of $d_\mu\psi$ at the corresponding initial vertices.
Jensen, $\sum w_r=1$ and integral $1/8$ of each transverse weight
give
$$
 \int\sum_r w_r |\nabla\Psi_r|^2\le 2w+o(1)
$$
since each edge occurs in eight cubes. To compute the Clifford sum,
compare each edge difference with the lower vertex difference
transported to the same root. The errors are transports of mixed
second differences along bounded transverse paths and the same
plaquette errors by changing paths. Section 4 gives
$$
           \int\sum_r w_r
             \left|\sum_\mu\gamma_\mu\partial_\mu\Psi_r\right|^2
           =o(1).
$$

For a spinor value $e$ of norm one and a tuple of derivatives
$u_\mu$, put $C u=\sum\gamma_\mu u_\mu$. Then $CC^*=4I$.
For every real unit $b$ the vector $(b_\mu e)_\mu$ has norm one
and its Clifford image has norm one. Its projections to $\ker C$
and the orthogonal complement have norms $\sqrt3/2$ and $1/2$.
Pair with $u$ and take the supremum over $b$. Applied to the unit
direction of $\Psi_r$ this yields, almost everywhere,
$$
 |\nabla|\Psi_r||\le
       (\sqrt3/2)|\nabla\Psi_r|+
       \tfrac14\left|\sum_\mu\gamma_\mu\partial_\mu\Psi_r\right|.
$$
The gradient of the norm is zero almost everywhere on its zero
set. No division at nodes is needed. Jensen and the $L^2$ triangle
inequality now give
$\|\nabla v\|_2\le(\sqrt3/2)\sqrt{2w}+o(1)$.
The sharp continuum inequality cited in Action §2 therefore implies
$$
        \liminf w\ge (8\pi/3)\sqrt{2/3}>6.84 .
$$
This contradicts (2) and completes the proof of (1).

The threshold $7.30$ is used with a strict margin throughout.
There is no lower bound asserted here for a spinor spread over
the full torus, or for a chiral state whose support cannot be
lifted. In particular the proof of (1) does not use a relation
between an eigenvalue of $D$ and a particle mass.
