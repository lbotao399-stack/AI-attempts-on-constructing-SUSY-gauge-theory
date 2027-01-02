# A power bound at the two heat margins for every polynomial

OpenAI Codex, 2027-01-01. D09. We use
[the many separated labels estimate §§2–4](../../research/overlap_adjoint_20261205/overlap_schedule_operators_dec26.md)
with [extension](extension.md), [jetlimits](jetlimits.md)
and [jointspace](jointspace.md). The small-width constants
in jointspace §2 alone would not suffice.

## 1. Uniform dependence on the separation

Write $m_l=M_{0,l}$, $w=(\Delta-4)_+$, $K=3(w+11)$.
For $n$ single labels of weight at most $\Delta$, separated
by $\delta\le1$ on the torus of side $d$, the uncorrected
continuum value with singleton scalar removal satisfies
\[
   |\omega_d(\prod_i O(v_i;f_i))|\le
      e^{Cd^4}\prod_i C\delta^{-K}|v_i|\|f_i\|_{C^{D+1}},
           \qquad D=\max(5,4+\lceil w\rceil).                      \tag{1}
\]
Here use the individual representatives before adding total
derivatives. Constants are independent of $n,\delta,d$.
Work with unit inputs. All joint counterterms between
distinct supports vanish. Use the evaluated sums over sets
inside the rooted supremum of jetlimits §2. Let $l_0$ be the
first level $m_{l_0}\ge C_1\delta^{-2}$ with $C_1$ so large
that this level is past all singleton references in use.
By orderstep $L_{l+1},p_l,b_l\le C_\eta m_l^\eta$ at every
$\eta>0$, hence $m_{l_0}\le C_2\delta^{-3}$.

At $l\ge l_0$ take radii $r_l=r_* m_l^{-w-1/10}$.
A singleton costs $C r_* m_l^{-1/20}$ by extension (2)
with $\epsilon=1/40$. For a fixed root and cover cost $b$,
each active label has a support point within
$C(1+b)b_l a_l$ of that root. Packing these $\delta$-separated
points in a lift gives at most $C(1+b)^4$ labels. One
cover unit pays this count. An entry on $j\ge2$ labels
requires $b\ge c(j-1)m_l^{9/20}$ by the traversal in
extension §4, since $\delta\ge(C_1/m_l)^{1/2}$ and
$b_l\le C m_l^{1/20}$. In jetlimits (2) with one label
per group one can therefore use $9/20$ throughout in place
of $19/20$. Indeed
\[
   2(w+1/10)\log m_{l+1}+\log(4(1+C_{J_{l+1}}L_{l+1}))
                      \le c m_l^{9/20}
\]
by taking $C_1$ large. The change to the parent radius
or directly to $r_{l_0}$ for an extracted scalar is paid
for all $j$ since $j\le2(j-1)$. The two absolute tree
bounds of extension §2 apply to evaluated arrays without
a count of partitions outside the sum. For small $r_*$
the argument of jetlimits (2) gives $C r_* e^{-c' m_l^{9/20}}$
for the multiletter sum. It starts at zero on the bare
list before integrating the first time.

Use $r=m_{l_0}^{-10}r_{l_0}$ below that level. Write $u_l$
for the total nonempty cost per root at radius $r$.
At $l_0$ it is at most $C r_*m_{l_0}^{-10}$. At a lower
step, with $L=L_{l+1}$ and $j=J_{l+1}$, it obeys
\[
 u_l\le C_j L u_{l+1}
         +\sum_{k\ge2}p_l^{k-1}u_{l+1}^k\le L^2u_{l+1}.
\]
The first cost is $L^4$ preimages times jets (1) at the
lowest nonempty weight three, after scalar extraction,
with no vanishing reading needed. The same bound includes
the scalar increments. No derivative test is needed on
these numerical arrays. The second cost is extension §2
with each ordered input list summed at a hit. Use the
ratio choice there and $p_l u_{l+1}\le1/4$ which closes
by $u_l\le C r_*m_{l_0}^{-8}$ and $p_l\le C m_{l_0}$.
At the finitely many initial levels one can absorb a
fixed extra product in the constant and decrease $r_*$
once more. The singleton scalars were removed. Remaining
scalar costs are bounded by
\[
 C d^4 a_0^{-4}\left(\sum_{l\ge l_0}m_l^4e^{-c'm_l^{9/20}}
             + m_{l_0}^{-8}\sum_{l<l_0}m_l^4\right)\le C'd^4 .
\]
The marked exponential, unmarked weights, packing and inverse
vacuum in level-zero units have cost $e^{Cd^4}$ as in
jetlimits §2. Integrate against the reference laws and the
empty bra. Recovering all $n$ labels costs $r^{-n}$ with
$r^{-1}\le C\delta^{-K}$. Pass first at fixed $d,n,\delta$.
This proves (1).

## 2. A single thin slab

Fix the finite space of single labels through weight
$\Delta$, including independent total derivative columns.
Use centered representative insertions and time reflection
$\theta$ on labels. Take
$j_0=D+1+\lceil\Delta\rceil$. In (1) replace unit costs
by the $C^{j_0}$ costs to cover all derivative placements.
On four-space on half-unit cells the chessboard bound
now assigns to each occupied cell containing only separated
singletons at mutual distance $\ge2\delta$ and face distance
$\ge\delta$ the factor
\[
            C\prod_{i\ {\rm there}}
                    C\delta^{-K}|V_i|\|f_i\|_{C^{j_0}} .            \tag{2}
\]
Indeed reflect that cell to fill the torus with $M^4$
copies, $M=2d$, and apply (1) before taking the
$1/M^4$ root. Every reflected copy has the same norm
up to a fixed factor. For disjoint supports no scalar
correction joins them. Singleton translation corrections
and centering are numbers bounded on a half-unit box by
jetlimits (4)–(5) and the same derivative norms. Expand
the resulting subset sum with its cost per label. Shift
the continuum configuration to align faces as in jointspace.
Cells containing other completed data pay their own fixed
bounds independently.

Let $\epsilon=1/(2m)$ for a positive integer $m$. For
$f$ supported in the middle half of $(0,\epsilon)$ with
spatial projection in a cube of side $1/8$, let
$A_\epsilon(V;f)$ be (2) of jointspace on this single
label. Then
\[
          \|A_\epsilon(V;f)\|\le
               C\epsilon^{-K}|V|\|f\|_{C^{j_0}} .                 \tag{3}
\]
Use (3) of jointspace with $\ell=1/2$ and $m$ slabs per
cell, the common time offset smaller than $\epsilon/8$,
and spatial margins at least $1/16$. The reflected
insertions are separated by at least $\epsilon/2$.
All interior cells now pay (2) with $\delta=\epsilon/8$.
The per-cell constants cost $C^{2n/m}$ and the finite
endpoint costs can depend on $\epsilon$ since they
disappear in the root limit for each fixed $\epsilon$.
This gives (3) on the **whole** completed space.
A partition with mesh $1/16$ extends the bound to
arbitrary spatial profiles with the sum of the sup norms
of the indicated derivatives on unit cubes. Spatial
translations preserve (3).

## 3. Four delta functions

For $V$ in this space let $\Phi_V$ denote the insertion
at the origin as a form. We give the construction. Put
$B(f)=e^{-\epsilon H} A_\epsilon(V;f)e^{-\epsilon H}$.
Translation in a time direction by small $s$ changes the
two exterior heats to lengths $\epsilon+s,\epsilon-s$,
by (2) of jointspace. Spatial translation acts by
conjugation with $e^{-iy\cdot\mathbf P}$. Thus a derivative
of the **test** under $B$ acts by the commutator with $H$
or $iP_j$. By the cone, for each multi-index the derivative
costs $C_\alpha\epsilon^{-|\alpha|}$ times (3) evaluated
on the undifferentiated test. The commutator calculation
is in operator norm after using both heat factors.

At $x=(\epsilon/2,0)$ take in each coordinate a cutoff
$\eta$ of width $\epsilon/16$ equal to one on its middle
half, with scaled derivative bounds. For $t$ in the middle
quarter and $J=j_0+3$, write in the variable $u$
\[
 \delta_t=\partial_u^J(\eta(u) k_t(u))-
   \sum_{l=1}^J\binom Jl\eta^{(l)}(u) k_t^{(J-l)}(u),\qquad
              k_t(u)=(u-t)_+^{J-1}/(J-1)! .
\]
The first inner test is $C^{j_0+1}$ with scaled norm
$\le C\epsilon^{J-1}$ and the other sum is smooth with
scaled norm $\le C\epsilon^{-1}$ (scaled means each
derivative costs one additional inverse length).
Take their tensor product and use the commutators for
the exterior derivatives. This gives a continuous
operator density near $x$ bounded by
$C\epsilon^{-N}|V|$, $N=\lceil K\rceil+4+j_0$,
since the order $j_0$ in (3) is total order. Integration
against a smooth test returns $B(f)$ by the displayed
identity, directly by Fubini and the commutator law on
the integrated tests. Taking $J$ larger gives derivatives
of every fixed order and uniqueness of continuous densities
identifies the results.

At the center write this density as
$e^{-3\epsilon H/2}\Phi_V e^{-3\epsilon H/2}$. This defines
a unique form on the range of this heat operator.
For two different widths restrict to the smaller range.
Their values there agree by common translation of the
insertions in (2) of jointspace, testing both sides
against compact positive classes and using continuity
of the densities at the center. These classes are dense.
This gives a form on the union of all positive heat
ranges, since successive widths have ratios at most two.
Putting extra heat on either side gives
\[
        \|e^{-uH}\Phi_V e^{-vH}\|
               \le C |V|\min(1,u,v)^{-N}\quad (u,v>0).             \tag{4}
\]
It represents the original single insertion between
strictly separated slabs at every point of the intervening
gap by translation. This also shows that a null single
label gives zero, and the form adjoint is $\Phi_{\theta V}$.
The identity is inserted separately as a constant.

## 4. Real-time distributions

Use $R=1+H$, an integer $p>N$ and the Laplace integral
for $R^{-p}$ on both sides of (4). The majorant
$(uv)^{p-1}e^{-u-v}\min(1,u,v)^{-N}$ is integrable, so
$\Phi_V$ extends continuously to the form domain
$D(R^p)\times D(R^p)$. For a Schwartz test $h$ define
\[
  \phi_V(h)=\int h(t,y)e^{i(tH-y\cdot\mathbf P)}
                 \Phi_V e^{-i(tH-y\cdot\mathbf P)}\,dt\,d^3y
\]
in forms there. On $\mathcal D_\infty$ of fullcone §2,
\[
 \|R^k\phi_V(h)\psi\|\le
    C_k |V|\Big(\sum_{l\le k+p}\|\partial_t^l h\|_1\Big)
                      \|R^{k+2p}\psi\|.                            \tag{5}
\]
Indeed $[H,\phi_V(h)]=i\phi_V(\partial_t h)$ by
integration by parts. Move $k+p$ left powers of $R$
through the form, testing on $R^{-p}\psi'$ on the left.
The form bound gives the right side times $\|\psi'\|$.
At $k=0$ this produces a vector by Riesz, at all $k$
the indicated domains and bounds by the spectral theorem.
Thus all these operators preserve the common dense domain.
The adjoint contains $\phi_{\theta V}(\bar h)$ there, so
each is closable. Translations act on the tests by the
ordinary shifts. Products have tempered estimates by
iteration and joint Fourier summation. No unbounded
electric generator was included among the compact link
measurements. The argument concerns the actual local
singlet fields, including those with electric curvature
indices, and gives no canonical link-momentum normality
from compactness of graph variables.
