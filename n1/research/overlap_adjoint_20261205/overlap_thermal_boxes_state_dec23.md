# The volume-first overlap state, local conditional weights and source limits

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14 and C18 at D01–D04 and D10.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use [the box estimates](overlap_thermal_boxes_rows_dec23.md)
at **894ee43e64d46124e81eaf8b50177b1d3e381705**.
First fix $a,\beta,0<m\le1$. Increase $N=32\cdot3^i$ to
infinity in all four directions with the original thermal
spin. We construct subsequential local limits at this stage.
For the second limit use the positive mass window of
[pressure (1)](overlap_thermal_boxes_pressure_dec23.md).

[Cut pressure §§1–3](overlap_cut_pressure_dec19.md),
blob **acaea8b437b5b982f341f64139e4df2a2106116b**, already uses
reflection and boundary matching for a scalar pressure, with a
sharper scalar rate in [surface pressure (1)](overlap_surface_pressure_dec20.md),
blob **d862e7dad4f166b37a0196f8c1093736581732f3**.
[Equilibrium §§1–4](overlap_cut_law_dec19.md),
blob **673a87cdc5f0acf3d6919deb5ce97a9fb0b0163c**, uses weak
limits for the pressure variational principle and translated
top laws. The new comparisons here concern local probabilities,
the actual conditional law and the full sequence of transported
source coefficients on the stated positive-mass window.

## 1. A change of finitely many links

Let $U,U'$ be admitted fields agreeing outside a finite
set $S$ of positive links. Use the signed shifts in finite
volume, moving any seams outside a fixed neighborhood when
increasing $N$. On the infinite lattice use the same local
Wilson formula. The Hermitian Wilson gap holds on finite
support vectors by [the local form (2)](plaquette_low_mode_count.md)
and therefore on the counting Hilbert space. The overlap
circle identity and $\|D_m^{-1}\|\le 1/m$ hold there by
spectral calculus. Define the following **relative** weight
on either space:
$$
     \rho(U,U')=
       \left|\det\left(1+D_m(U)^{-1}
                              [D_m(U')-D_m(U)]\right)\right|^{1/2}.   \tag{1}
$$
In infinite volume this is the Fredholm determinant of
identity plus a trace-class operator, defined by trace-norm
limits of finite-rank determinants. At finite volume it equals
$p_m(U')/p_m(U)$ with the original positive orientation.

Here are uniformity details for this limit at fixed $m$.
For $\delta$ the largest chord between corresponding changed
links, the Hermitian Wilson difference has trace norm at
most $C|S|\delta$ by the finite hopping formula. The same
is true for the difference of $1-H^2/64$, whose norm at
each field is at most $127/128$. Telescoping the sign series
of [filter (4)](overlap_spatial_filter_dec22.md), the difference
of terms at power $r$ has trace norm bounded by
$C|S|\delta(1+r)(127/128)^{\max(0,r-1)}$.
In particular the trace norm inside (1) after subtracting one
is at most $C |S|\delta/m$. The same estimate applies with
the two arguments interchanged. Thus
$$
            |\log\rho(U,U')|\le C |S|\delta/m .                      \tag{2}
$$
For example the upper estimate follows from
$|\det(1+T)|\le\exp(\|T\|_1)$ and the lower by the inverse.
These determinant facts follow already on finite matrices
by the exterior expansion. For a rank-one increment of
trace norm $d$, multilinearity and the exterior minors
bound the change by $d\exp(\|T\|_1)$: expand $T$ in rank-one
singular terms, use the Gram bound one on the unit-vector
minors and sum over subsets. Split a general increment
into singular terms to get the bound
$d\exp(\|T\|_1+d)$. This proves continuity and independence
of finite-rank approximation. The product identity passes
from finite matrices by the trace ideal inequality. In
particular $\rho(U,U')\rho(U',U'')=\rho(U,U'')$ whenever
the changes are on the finite set.

The truncated sign difference has range and domain supported
in a finite neighborhood of $S$. Approximate the inverse
multiplying it in operator norm by
$$
      \sum_{\substack{0\le r\le l\\{\rm powers}}}
             (1-D_m^\dagger D_m)^r D_m^\dagger ,
$$
then replace every sign in this finite polynomial by its
truncation. The untruncated series has geometric ratio at
most $1-m^2$. The errors in the relative matrix tend to zero
in trace norm uniformly on admitted pairs, first choosing
finite orders and then taking any torus containing the
resulting neighborhood in its lift. Padding the common
finite matrix by zeros off that neighborhood does not affect
its relative determinant. Thus (1) is uniformly approximable
by functions of finitely many links. This also proves the
same local approximation for any fixed entries of $D_m$
and $D_m^{-1}$ in their own spaces. No determinant of the
whole infinite-volume vacuum is used.

## 2. Compactness in variation on each finite link set

For the shifted gauge factors $w_p=e^{-\beta E_p}w(U_p)$
we have, uniformly in $N$ at the fixed parameters,
$$
                     \mathbb E_m[-\log w_p]\le C_{\beta,m}.          \tag{3}
$$
Indeed $p_m\le1$ and $w_p\le1$. Nonnegative relative
entropy to product Haar bounds the mean sum of these
nonnegative logarithms by minus the log shifted partition.
The latter is at most $C_{\beta,m}V$ using $p_m\ge m^{6V}$
and restricting all links to a fixed small ball. Translate
each orientation separately.

Fix finitely many links $S$. On the event that all their
incident factors exceed $\epsilon>0$, arbitrary independent
left multiplications within chord $\delta$ of one preserve
admission for small enough $\delta$. Their log gauge ratio
tends uniformly to zero as $\delta\downarrow0$, by the
continuity on the compact group and the fixed lower bound.
Their fermion ratio has the same property by (2).
The complement has probability at most
$C_{\beta,m,S}/|\log\epsilon|$ by (3). For a simultaneous
translation $g$ on these links and probability density $p$
of the whole law relative to Haar, use
$$
   \|p-p\circ g\|_1=2\int(p-p\circ g)_+\,dU .
$$
This charges the complement only under the original law,
regardless of how small its collars may be. First decrease
$\delta$, then $\epsilon$. The resulting translation modulus
tends to zero uniformly in $N$. Marginalization contracts it.

Consequently all the marginal densities on $S$ form a
precompact set in $L^1$. Convolve on the left with a smooth
probability kernel supported near the identity to within any
prescribed common $L^1$ tolerance. The convolutions have a
uniform supremum and modulus of continuity from the kernel
and unit integrated mass, so are uniformly precompact by
compactness of the finite group product. This proves the
assertion. Extract on an increasing sequence of finite link
boxes. Consistency gives a probability $\nu$ on infinite
links with convergence in total variation on **every** finite
link set along one subsequence. It is translation and gauge
invariant by the finite identities. Every face has strictly
positive weight $\nu$-almost surely by (3) and truncation
of the logarithm. This holds simultaneously by countability.

## 3. The conditional gauge probability and the Majorana polynomial

Write $U^Y$ for replacing the links in $S$ by the array $Y$,
and $w_S$ for the product over all faces meeting $S$.
For $\nu$-almost every exterior the conditional probability
on $S$ is
$$
 \boxed{\displaystyle
 \frac{w_S(U^Y)\rho(U,U^Y)\,dY}
      {\int w_S(U^{Y'})\rho(U,U^{Y'})\,dY'} .}                      \tag{4}
$$
Here $U$ is any one strictly supported completion for this
exterior, $dY$ is product probability Haar, and terms with
zero $w_S$ are set to zero before evaluating a new operator.
The denominator is finite by (2), positive by continuity of
the finitely many factors near the chosen completion, and
the conditional probability is independent of that choice
by the product identity.

To prove (4), exchange the original $S$ entries of $U$
and the proposed $Y$ in the joint measure
$$
             d\nu(U)\,dY\ w_S(U^Y)\rho(U,U^Y)^{1/2}.
$$
At finite volume this exchange is exact because the two
Majorana factors there are $\sqrt{p_m(U)p_m(U^Y)}$ and
the gauge factors are symmetric. The identity passes to
the limit on bounded cylinder tests by (1)–(3) and local
variation convergence: keep the local indicator of positive
new incident faces, and use the uniform finite-matrix
approximations of §1 on that set. Such tests determine
the exchange identity on the full product space. Disintegrate
over the unchanged exterior. With reference completion $U_0$
and $r(Y)=\rho(U_0,U_0^Y)$, multiply this symmetric measure
by $\sqrt{r(Y)r(U|_S)}$ on the supported set. The product
of the conditional law in the original entries with
$w_S(U_0^Y)r(Y)dY$ is then symmetric. Comparing marginals
proves (4). The existence of a strictly supported completion
holds for almost every exterior by §2.

At any fixed finite list of fine positions, take the full
Majorana source coefficients using the skew source matrix
$D_m^{-1}C^{-1}$ in the positive convention, the field-order
signs and the original equation correction. The position
matrices have bounded norms at fixed $m$. Their entries and
polynomials converge as local readings with **any bounded
measurable gauge multiplier on finitely many links**. Indeed
first take a common finite stencil by §1, apply the marginal
variation convergence there, then send the approximation
error to zero. The estimates hold in variation as measures
on those links by taking the supremum over the multipliers.
Integrate the resulting infinite-lattice conditional
polynomial against $\nu$. The finite shift identity passes
to it coefficientwise; equivalently $D_mD_m^{-1}=1$
and $D_m^T C=C D_m$ give the original mixed contact.
At fixed cutoff a compact physical support has finitely
many slots, even with all the nested grids. The exponential
norm is dominated at fixed total radius by
$\exp(C_R(1+a/m))$ on the smeared columns, so the finite
coefficient argument extends by exhaustion to those lists.

## 4. Two orders giving the same restricted hierarchy

For every $j$ choose any such thermodynamic subsequence and
state at the same $m=m_j$ as the insertions, with
$a\beta^{-1/10}\le m_j\le1$. At this fixed cutoff take
the inner limit of the normalized coefficients. For any
fixed compact physical tests their finite supports and
observed products eventually lift, so [rows (3)–(4)](overlap_thermal_boxes_rows_dec23.md)
pass to the limit with unchanged constants. For the species
and radii there, let $j\to\infty$. In particular
$m_j=a\beta^{-1/10}$ gives $m_j/a\to0$.

The resulting coefficients coincide with those for **every**
joint sequence $i=i(j)$ with $3^{i-j}\to\infty$. They also
coincide with the order taking $j\to\infty$ on physical tori
of fixed side $3^k$ for every sufficiently large fixed $k$,
then $k\to\infty$. Indeed in all three cases the comparison
is the same [mixed continuum exponential (2)](overlap_thermal_rows_frames_dec23.md)
on the fixed enlarged support, with a common Haar variable
per distinct subdivided edge and the same seam conventions.
The error bound is uniform in the larger periods. This
argument compares the limits of the stated observables.
It asserts no uniqueness of the infinite lattice state at
a fixed cutoff, no interchange for the massless original
action and no interacting separated gluino limit.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
