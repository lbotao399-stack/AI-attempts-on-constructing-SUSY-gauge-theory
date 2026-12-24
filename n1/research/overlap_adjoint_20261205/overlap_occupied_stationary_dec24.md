# A common stationary graph and scalar through an arbitrary block history

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C16, C17. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [curved transfer](overlap_occupied_curvature_dec24.md) through
**68a3c6d88eba8f3ba854e23389bd8cfb5a561e9e**.
We adapt [November Lemma 119.1, pp. 961–965](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
to one adjoint spinor per gauge site. The time seam is kept.
The gauge comparison uses the same source, Definition 3.1, §7.1,
Theorems 8.1 and 9.1. It is an **auxiliary integration**
inside the original expectation.

## 1. What is iterated

Take a fixed sufficiently large power $L$ of three, the same
smoothing index $J\ge 6$ in the gauge predictor at each level,
and one fixed positive noise stiffness of §7.1. The periodic
gauge sides are $n_s=n_0 L^s$ with $n_0$ divisible by four,
above a fixed lower bound. The finest level is $s=N$;
$M=L^{N-s}$ is the accumulated width at level $s$.
The spacing ratio, period, index and faithful group representation
satisfy Definition 3.1 and Theorem 8.1 with $SU(2)$ in the
two-dimensional representation. For the Wilson germ fix
the derivative orders and an auxiliary band of §7.2,
then increase $n_0$ for its geometric requirements.
The unmasked linear and classical data in §§7.3, 8 and 9
are independent of the inverse coupling. We do not assume
that one $n_0$ pays the full localization radius for
arbitrary terminal coupling. In particular
$$
 \langle X,Y\rangle=-\tfrac12\operatorname{Tr}(XY),\qquad
 s(U)=1-\tfrac12\operatorname{Tr}U .
$$
The argument distinguishes the price $s(U)$ from a level $s$.
Use exactly the rooted gauge predictor, tag law and normalized
noise of §7.1, conditional on the finer links. Its integral over
coarser links and tags is one by right invariance and the
normalized local choices. The Wilson stationary history of
Theorems 8.1 and 9.1 starts with this price. In the physical
bare density its coefficient is $\beta+2\kappa$ after removing
the constant and **keeping** $r(2-\operatorname{Tr}U)$ and
the support of [the collar (16)](three_loop_step_and_collar_remainder.md),
blob **784f8b8f8ad713c7af7167c6fda6379427db106f**.
Here $\kappa$ denotes only the collar coefficient.
The unscaled $r$ has zero degree-two term and enters the
regular correction on its small-field chart. The stationary
calculation does not analytically continue it or the cutoff.

For fermions use the comparison column in [bands (1)](overlap_occupied_bands_dec24.md).
Explicitly the convolution of four centered uniform probability
boxes of side $L$, translated to each coarse root, has its
entries multiplied by $L^2/\sqrt L$ and by adjoint transport
along coordinate paths averaged over the orders. Include the
spin signs on the cover. In an identity chart use the actual
fine gauge arguments. The column may also be used with a
compatible field coinciding with them near identity. Its action
on kets is [chain (2)](overlap_occupied_chain_dec24.md).
The bra is unchanged for **every** fine ket. This inserts
the auxiliary integration after any measured fine word,
including a word computed first by the actual noisy kernels.
It does not identify two different block observables.

For each level let $G_s$ be the sum of rows of degrees one
and two in transported curvature coordinates, $I_s$ a scalar
of degree two in the same coordinates, and put
$$
 P=P_M,\qquad C_s=(1-P)G_sP,\qquad
 v_s=e^{-I_s}\bigwedge(1+C_s)\Psi_P .
$$
Begin with $G_N=I_N=0$. Use the stationary fine field $V(B)$
at given coarse potential $B$, as in (119.7)–(119.10). For
one step $s+1\to s$ use the fine graph in
[rectangular (3)–(6)](overlap_occupied_determinant_dec24.md),
and write $\lambda(B),Y(B)$ for its output scalar and graph.
Write $S_{\rm cl,s}^{[2]}$ for the degree-two part of one unit
of the retained coarse gauge action and $[\,]_{\le2}$ for the
constant, linear and quadratic Taylor terms in $B$.

There are rows with common strictly positive exponential rates,
bounded independently of $s,N,n_0$, and real numbers
$|u_{f,s}|\le C_L$, such that
$$
 \begin{aligned}
 [Y-C_s]_{\le2}&=0,\\
 [I_{s+1}(V)-\log\lambda+\log\lambda(0)-I_s]_{\le2}
                 &=u_{f,s}S_{\rm cl,s}^{[2]} .                       \tag{1}
 \end{aligned}
$$
Here (1) uses **periodic spin only to determine the coefficients**.
On the physical antiperiodic time lattice use these very same
rows with their spin transports. Each equality then has an
error at most $C_L e^{-c_L n_s}$ in the rooted Taylor
bounds below (per site for the scalar). The error in (1) is
part of the physical correction. In particular for any
$j\ge0$ the errors from levels $s\ge j$ sum to at most
$C'_L e^{-c_L n_j}$ with a possible decrease of $c_L$.
The periodic calculation never takes a logarithm of the
periodic massless partition function.

## 2. Symmetries of the matched terms

At every finite side the stationary branch is unique in a
tree slice near identity, by Theorem 8.1, (8.37) and the
implicit function theorem. Changing forests transports this
branch by the unique fine site gauge setting the second tree
links to one and fixing every root. Indeed any nearby slice
variation can be returned to the first tree slice by such
a gauge. The rooted action is invariant under it, so the
transformed critical field is stationary on the second slice.
The transfer column transforms at its two endpoints, and the
root gauges are the identity. Unitary gauge covariance of
both paired wedges, the bra and the substitution now identifies
the two transferred graphs and scalars. The same argument
with nontrivial root values gives coarse covariance. Thus
one may use a translation-related family of forests.

On periodic spin, signed coordinate permutations are exact.
For a reversal take the antiunitary in rotation §1 with its
overall phase fixed on the filled plus wedge. This is possible
because the complementary image of plus is plus. It carries
$\Psi_P$ to the canonical wedge of the transformed projection:
apply [rotation (1)](overlap_occupied_rotation_dec24.md) with
input $P_+$ and use covariance of both centered generators.
For the spin lift $R$, anticommutation sends
$d\Gamma(C_s)$ to
$\overline{\operatorname{Tr} C_s}-d\Gamma(R C_s^\dagger R^\dagger)$.
The trace is zero, and $-R C_s^\dagger R^\dagger$ is an
output particle–hole graph. To check the transfer itself,
a plus creation at a coarse site passes to the fine column,
and a minus removal passes to the same column, by rectangular
§1. The reversal interchanges the two rules with the fixed
phases, since the column is real and spin blind and its
coordinate orders are averaged. The bra fixes the remaining
scalar. These identities on the complete set of words
give the intertwining. The same proof without the interchange
gives the proper rotations. Quaternionic reality is preserved
by all the matrix operations. In particular $\lambda>0$
near identity and its real logarithm is invariant. These
laws permit averaging the constructed rows under translations,
the signed group, color and spin reality. For the adjoint
on $SU(2)$ the only real invariant color bilinear is a
multiple of the specified inner product, since rotations
about three independent axes commute only with scalar
matrices in the real three-dimensional representation.

## 3. Bounds and the graph recursion

Use the length and weight of (119.2) and Lemma 119.1.
For a term from $u$ to $v$ with $k$ based curvature labels,
its length $m$ is their sum of radii from $u$ plus
$d(u,v)$ in periodic maximum distance. A winding label
has radius the side. Use the sum of absolute coefficients
with weight $(1+m)e^{a m}$ at fixed $u$, also controlling
the reversed row. The scalar at $o$ uses the sum of the
two radii from $o$. Paths from the anchor use shortest
representatives, with ties carried as labels, and lengths
bounded by $C(1+m)$. A curvature is the Lie coordinate of
the plaquette or full-period loop transported to the anchor,
using $k(U)$ of §7.1 of the manuscript. Its linear part is
the circulation. All such kernels and fixed derivatives
are absolutely summable in connected length at smaller
rates, since a path of length $m'$ costs at most
$C_j(1+m')^j$ after $j$ differentiations at real links.

If a degree-$k$ row is added at the input while lower
degrees stay fixed, its contribution to the degree-$k$
graph is exactly
$$
             E_p^\dagger [G_{s+1}]_k(A_{\rm tr} B) E_h .            \tag{2}
$$
Here $A_{\rm tr}$ is the tree-slice linear response,
and the ends are the free ones. This is rectangular (8)
at identity. The factors $1-P,P$ can be omitted since
the two free ends already have these ranges. Theorem 8.1
gives, for the curl of $A_{\rm tr} B$, the row $\Psi$
on coarse curls with exponential sum $C/L^2$ centered
at the parent of a fine plaquette, and first fine difference
sum $C/L^3$. The tree gradient drops out. These constants
and the rates in scaled distance precede the choice of $L$.

For ordinary plaquettes, substitute the curl rows in (2).
The new length is at most $m/L$ plus a fixed constant,
$k+1$ times the displacement of the first coarse end from
its parent, the other end displacement and the $k$ curl
displacements. At small $a$ these displacements and one
moment fit in the fixed stronger rates of the curl and
[end (8)](overlap_occupied_ends_dec24.md). The sum at
one coarse endpoint first over the adjacent fine endpoint,
then over its row, then over the opposite coarse endpoint
costs at most
$$
        C L^{5/2} L^{-3/2} L^{-2k}
                             \|[G_{s+1}]_k\|_a
                = C L^{1-2k}\|[G_{s+1}]_k\|_a .                     \tag{3}
$$
Here the norm means the underlying curvature coefficient
sum. Reversing the endpoints can equivalently sum over
translations of the same terms with the second endpoint
fixed, carrying their original anchor. If rebased at $v$,
the length is at most $(k+1)m$. The inherited estimate
then uses $(k+1)m/L$ in the output exponent against $m$
in the input. For a generated row reduce the available
rate once before fixing it. The periodic gauge
average does not change the estimate. A winding input
has $m\ge L n_s$. In a coarse axial gauge the linear
response of a winding slot costs at most
$C_L(1+n_s)^7$, by summing $L n_s$ links, at most
$4 n_s^4$ coarse links per response and at most
$C(1+n_s)^2$ circulations per link after axial expansion.
The output length is at most $3n_s$. Thus (3) holds also
for these terms on increasing the minimum side, since
every fixed polynomial times $e^{-a(L-3)n_s}$ tends
to zero. Use this last argument **after** fixing each rate.

To construct the new part at order $k$, omit the incoming
row of degree $k$ and subtract the already fitted lower
coarse row with its complete projections and transporters.
The unmatched coefficient vanishes in lower degrees.
At a positive rate $c$ its Taylor kernel satisfies
$$
 \sup_u\ \sum_{\substack{v,e_1,\ldots,e_k\\
                      \mathrm{endpoint\ and\ link\ arguments}}}
  e^{c(d(u,v)+\sum_{\ell\in\{1,\ldots,k\},\,\mathrm{slots}} d(u,e_\ell))}
     \|H_k(u,v;e_1,\ldots,e_k)\|\le C_L .                           \tag{4}
$$
To verify this, the inverse slice Hessian has an exponential
row bound at fixed $L$ by (8.37) and exponential conjugation:
conjugating by $e^{c d(o,\cdot)}$ changes the operator by
at most $C_L c$ by its two weighted sums. Choose this below
half the gap. The inverse entries then decay exponentially,
and a smaller rate sums them in either order. The second
stationary coefficient is this inverse applied to the cubic
force in (119.10), bounded by the path estimates of
Theorem 9.1. Thus the first two stationary derivatives have
the same rooted bounds. In the compressed calculation
use curved transfer (4)–(6), differentiating through the
finite products and inverses. Each differentiated path
retains all its link arguments. Their distances to the
root are bounded by the connected length and their number
by its fixed powers. This proves (4) with constants depending
only on $L$ and the lower-order bounds. At zero incoming
graph, end (5) gives zero transferred graph at identity.

Gauge covariance and the vanishing lower degrees imply
that the multilinear form in (4) kills a gradient in
each argument. Indeed a gauge with exponent $t\phi$
changes the linear argument by the gradient and the two
endpoint rotations act as the identity on the leading
term. Polarize this equality. In the axial gauge rooted
at $u$, each slot at distance $r$ is the circulation of
a loop of length at most $9(1+r)$. Sorting steps gives
at most $C(1+r)^2$ plaquette and period circulations
of radii at most $C(1+r)$, keeping the winding residue.
Replacing these linear circulations by their actual
curvature coordinates, restoring the endpoint transport
and taking the averages of §2 gives a row of bounded norm
at a smaller positive rate. The unmatched graph lies
in the complementary-to-occupied block in the sense
$(1-P)H_k P=H_k$ at identity. Projecting the new row
with the actual projections therefore reproduces its
leading term.

Choose $L$ with the factor in (3) below $1/2$ at both
degrees. First bound the generated degree-one row by
$B_1$ and use radius $2B_1$. With these bounds and
the matched lower term, bound the generated degree-two
row by $B_2$ and use radius $2B_2$ at its own rate.
Each transport in (3) preserves its input rate.
This proves the graph induction without an iteration
of rate decreases.

## 4. The scalar with one matter site per gauge site

Root the transfer logarithm at the diagonal entries of
$\tfrac12\log Z$ from curved transfer (4). Each trace over
spin and color at a fixed coordinate site is invariant under
site gauges. Sum fine roots in a cell at their coarse root,
including the coarse entries once. The same conjugation,
path and inverse estimates prove (4) for the rooted quadratic
term, with $u$ the root and no second endpoint. Subtract
the identity value. The first derivative vanishes by color
invariance, so each Hessian kills gradients. The same axial
expansion now bounds the generated curvature array by $B_I$
at a positive rate $a_I$ fixed after the graph radii.

Impose zero ordinary plaquette-pair moment at each anchor,
separately for each orientation pair. For the inherited scalar
at a fine anchor $o$ replace a product of the two curl rows by
$$
             \Psi_p\otimes\Psi_{p'}
                       -\Psi_{p_o}\otimes\Psi_{p'_o},
$$
using plaquettes of the same orientations at the anchor.
The subtracted product sums to zero over the ordinary
labels. For total radius $t\le\sqrt L$ telescope the
first differences in Theorem 8.1. The two rows cost
$C t/L^5$ in the weighted output sum, because the parents
move by a bounded distance. For $t\ge\sqrt L$ the two
products separately cost
$C L^{-4}(1+t/L)e^{a_I t/L}$ up to a fixed constant.
Dividing by $(1+t)e^{a_I t}$ gains $C/\sqrt L$.
Windings have the same exponential reserve as in §3.
The $L^4$ fine anchors per cell thus give the bound
$C L^{-1/2}\|I_{s+1}\|_{a_I}$.

After the signed averages the total ordinary moment is
a common scalar $m$ times the identity on oriented
plaquettes with one chosen orientation per plane. Reflections
eliminate distinct pairs of planes and permutations equate
the diagonal entries. Use a real array with the color inner
product included and **no** factor $1/2$ in its coefficients.
The unit gauge quadratic form is
$\langle d_1 B,\widetilde H_0 d_1 B\rangle/2$, with
$\widetilde H_0(0)=1$ by Theorem 8.1. The array with
this functional and its curvature rows based at their
first plaquette therefore has moment $1/2$. Transport
the other curvature to that base, average the orientations
and subtract $2m$ times this array. The result has zero
ordinary moment. Hence
$$
                  u_{f,s}=2m .                                      \tag{5}
$$
Here there is one matter anchor per gauge site. The
sixteen-corner distribution of the donor is absent.
The metric has a common exponential bound before $L$,
so this correction is a bounded linear operation of norm
$C_0$ independent of $L$ at sufficiently small rates.
Choose $L$ also with $C_0 C L^{-1/2}\le1/2$ and take
the scalar radius $2 C_0 B_I$. The moment bound gives
the asserted $C_L$ estimate on the extracted coefficient.

## 5. Returning the matched coefficients to the thermal box

For the periodic construction use the actual periodized
kernels with all paths recorded. Transfer each graph
row to the thermal system by inserting the spin sign
on its endpoint path. Based curvature labels are gauge
variables and have no spin sign. The free symbolic
coefficients, the choices of paths in each elementary
operator and the rooted gauge critical branch are common
to both spin structures before the insertion of signs.
This holds also for the matrix inverses and logarithm:
use the free convolution and the convergent product
expansions of curved transfer §§2–4. The spin character
of a concatenation is the product of the characters.
The free contour inverses use the same analytic symbol
on both meshes, by end (4) including zero. Thus the
Taylor coefficients on either torus can be evaluated
by the very same sums with path signs, including the
link derivatives. Use the row coefficients **just
constructed** for both evaluations. There is no comparison
of two separate recursive choices of coefficients.

For a diagonal trace a sign difference requires a path
winding in time, of length at least $n_s$ in coarse units.
For an open kernel first multiply the periodic entry by
the sign along a chosen shortest path between its endpoints.
A term disagreeing with this sign has length at least
$n_s/2$. The same holds for paths with fine portions,
counting a fine step as $1/L$ and a coarse step as one.
Unused connected branches do not reduce this lower bound.
The common exponential estimates behind (4) and the scalar
bound include the lengths of these spin paths, also for
the graph rows since their endpoint path lengths are
bounded by $C(1+m)$. A fraction of their rate pays for
$C_L e^{-c_L n_s}$ and leaves a positive rate for (4).
Subtract the periodic identities with these entry signs.
This gives the thermal errors in (1), uniformly through
degree two. For the scalar the statement concerns the
sum of rooted absolute error bounds divided by volume
after the periodic identity is subtracted. Symmetry of
a fixed thermal mesh under exchange of a temporal and
a spatial axis was never assumed.

The bounds are for the stationary Taylor data of the
auxiliary integration. They do not compare the complete
fluctuation integral to its stationary terms.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
