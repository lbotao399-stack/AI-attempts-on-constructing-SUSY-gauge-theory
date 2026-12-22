# Joint raw Wilson hierarchy at diverging lattice sides

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana C14,
D02–D04. Li Botao, operator. OpenAI Codex GPT-6 /root,
22 December 2026 UTC. [Target](wilson_growing_pair_target_dec22.md).

## 1. A single sequence for all fixed orders

Use [raw readings (1)–(4)](wilson_raw_hierarchy_dec22.md)
at **b355ea220a50f90b3e75e1b8234eab6e4d9ee00f** with
$a=(36\cdot3^j)^{-1}$, $N=36\cdot3^{2j}$,
$\beta=4/g^2=4\log N$, $|m|\le1/2592$.
Keep the cube, negative Majorana exponent, charge divisor,
thermal spin, original $Z_1$ and ordered source polynomial.
The insertion at each label is the time-first tree transport
of one of
$$
       a^{3/2}D_W(m)\lambda,\qquad
       a^{5/2}\lambda,\qquad a^2 F_p/g .
$$
Use the original equation–equation correction only. There is
no external gauge product in this statement. Use arbitrary
smooth joint tests $\Phi$ on fixed compact physical support
with the seminorm $\mathcal T$ of [spacetime readings §1](wilson_spacetime_readings_dec22.md)
at **1ebfc45c795f3c1142ad07182b254974df895fef**, the maximum
supremum norm after $(1-\Delta)^4$ in any subset of the
arguments with physical Laplacian $\Delta$.

Take arbitrary ternary tree sides $b_i$ dividing $3^j$,
one per label, and put $B=\max_i b_i$ (one for the empty list).
Write $k,l,n$ for the counts of equations, ordinary gluinos
and clovers in this order. For $k=l$, $n=2q$ define the
comparison at this very cutoff by
$$
 \mathcal J(\Phi)=(-1)^{k(k-1)/2}
  \sum_{\substack{\pi\in S_k\\{\rm partner\ permutations}}}
    \operatorname{sgn}(\pi)
    \left(\prod_{i\ {\rm equations}}c_{i\pi(i)}\right)
    \sum_{\mathcal M\ {\rm clover\ pairings}}
      \left(\prod_{\{i,j'\}\in\mathcal M}K_{ij'}\right)
                         \int\Phi_{\pi,\mathcal M}.                 \tag{1}
$$
Each identified pair uses one physical argument with
Lebesgue measure. For an equation and its partner $c_{ij'}$
is the original $C^{-1}$ spin contraction times the inverse
adjoint metric entry and $(\min(b_i,b_{j'})/\max(b_i,b_{j'}))^4$.
For a clover pair set $D=\max(b_i,b_{j'})$. Its $K_{ij'}$
is the inverse adjoint metric entry times
$$
         D^{-4}
           \sum_{\substack{u\in[0,b_i)^4,\ v\in[0,b_{j'})^4\\
                                  {\rm lattice\ offsets}}}
                           P^{\rm cl}_{p_i,p_{j'}}(u-v) .           \tag{2}
$$
The scalar here has modulus at most one by the operator
norm of the curl projection, the clover averages and the
counting norms $b_i^2,b_{j'}^2$ of the two cell indicators.
For $k\ne l$ or odd $n$ put $\mathcal J=0$ and take $q=0$ in the error convention below.

Write $R=\lfloor\beta^{1/24000}\rfloor$, $r=\lfloor\sqrt R\rfloor$.
For the original ordered reading $\mathcal I$ and $B\le r/100$
there are constants $C_0,d$ depending only on the fixed orders
and support, uniformly through the mass cap, such that
$$
 \boxed{\displaystyle
 |\mathcal I(\Phi)-\mathcal J(\Phi)|
 \le C_0\mathcal T(\Phi)
 \left[a\beta^d+
 B^{10q}\left(R^{-3/16}(1+\log R)^{1/4}
              + B^3(1+\log R)/r\right)\right].}                    \tag{3}
$$
Omit the whole $B^{10q}$ term unless $k=l$ and $n=2q\ge2$.
For $k=l$, $n=2$ one may replace that term by
$B^7(1+\log R)/R$.

In particular the error goes to zero for each fixed order
on **every common choice** $\log B=o(\log\beta)$. At a
specified order $q\ge2$ the range includes $B\le\beta^\alpha$
for $0<\alpha<1/(1280000 q)$. For $q=1$ one can take
$0<\alpha<1/168000$. These follow by comparing the powers
$10q\alpha<3/(16\cdot24000)$ and
$(10q+3)\alpha<1/48000$, or $7\alpha<1/24000$ respectively.
Both the cutoffs and the sides vary in this limit.

For an explicit common sequence use
$b_i=3^{n_i+\lfloor\sqrt{\log\beta}\rfloor}$ with each
$n_i$ a fixed nonnegative integer. At every fixed order
replace (2) in the limit by its inverse metric entry times
[raw contact (3)](wilson_raw_contact_dec22.md)
at **2d1df00f8f9f1c5991406ef89a9663de21c5bab2**, with the
fixed ratios of each side to the larger. Thus on equal
sides the clover covariance is exactly one half the identity
on the six planes. The mixed $01,02$ entry for unequal
sides with the same corner is strictly negative by (4) there.
The only surviving fermion pairs are the given equation
contacts. No propagating physical gluino or separated
interacting covariance is inferred from these contacts.

## 2. Size of every term outside the pair sum

The polynomial identity [critical products (3)](wilson_critical_products_dec21.md)
at **a71f928510b93ca042d71b72a31e3ead6c82b118** applies
before gauge integration, including singular matrices.
For $k>l$ it gives zero. Otherwise assign the equations
to distinct ordinary slots, with $a^4$ per forced site
and $p=l-k$ ordinary rows left. Odd $p$ gives zero.
Project the external adjoints at each root onto invariants.
The projection with one index vanishes and that with two
is the inverse metric times the dot divided by three.

For fixed positions the cost before the site weights is
$C\beta^{n/2}$. Expand the bounded number of clover leaves
and row insertions. On each transition keep all path
strands as adjoint tensors with their complete spatial
rotations. A branch is monotone in time. Each row, leaf
and root projection contributes a bounded number of
endpoint maps. Nonadjoint slots occur only in neighboring
pairs on the bounded list of temporal leaf cuts. The
adjoints have bounded count on each cut and total count
$O(B)$, so critical products (1)–(2) by its cutwise proof
costs a bounded factor. This does not require separating
the strands into a number of entries growing with the
path lengths.

Join labels by common roots and by each equation assignment.
If there are $v_0$ components and $d_0=2k+p+n$ labels,
each component of size $t$ uses one anchor costing $C a^{-4}$
and at most $(C B)^{4(t-1)}$ choices for the others. Each
has size at least two. After weights the bound is
$$
           C\beta^{n/2} B^{4(d_0-v_0)}
                  a^{p/2+2(d_0-2v_0)}\,\mathcal T(\Phi).             \tag{4}
$$
Here the exponent is $4k+5p/2+2n-4v_0$.
Unless $p=0$ and all components are pairs this costs at
most $C a\beta^d\mathcal T(\Phi)$ for a fixed $d$, since
$p$ is even and $B\le\beta$. In particular this treats
the odd-clover case. For the remaining equation pair the
paths from the common root coincide on the smaller cell
because its extra leading digits are zero. There are
$\min(b_i,b_{j'})^4$ choices of common offset. For a
clover pair the projected scalar is precisely the
unaveraged pair of [growing column §1](wilson_growing_column_dec22.md).
Restore independent root sums as in raw readings §2.
Coincidences of distinct pair roots force a larger
component and cost at most $C a^4\beta^d\mathcal T(\Phi)$,
also on the independently projected expression.

### 2.1. Spacetime tests

For the remaining pair sums replace each argument by
its pair root. The first derivative bound from the
absolutely summable separated Fourier expansion of raw
readings §3 costs at most $C\mathcal T(\Phi)$ including
its coefficient sum. The support is enlarged by a fixed
margin. The displacement costs $C aB$, and all offset
counts at these fixed orders are bounded by a fixed
power of $\beta$. Thus the replacement costs
$C a\beta^d\mathcal T(\Phi)$. Work on each separated
term with bounded deterministic profiles on the fixed
boxes. Each equation root uses $a^4$ and a mesh with
step $a\max(b_i,b_{j'})$. Its sum, after the common offset
count, costs a constant. It gives $c_{ij'}$ and the
corresponding integral up to $C a\beta^d$ errors by
the first derivative bound. These quadrature estimates
are summed using the same Fourier weights, with at
most one derivative taken in any telescoping term.

## 3. A common signed trace for the clover pairs

Fix a choice of offsets in every clover pair. There are
at most $B^{8q}$ such choices. Each pair contributes
$a^4$ per root. Keep $a$ for the time quadrature. The
spatial profiles are bounded by $C a^3$ after the
restriction to the root subgrid, with support in a
box of side $C/a$ in lattice units. They meet growing
column §1. The interval there is centered at the
earlier of the two clover centers, a fixed offset
from the root time. Time tuples whose padded intervals
meet or touch cost $C a\beta^d$ in total, by (4)'s
fixed-position estimate and at most $C r$ choices
for a constrained time. Indeed one time sum now
costs at most $C ar$ and the others are bounded.
All omitted scalar time tuples obey the same bound.

For the other tuples the exterior of the box contains
at least $N/2$ blank slices eventually. Start immediately
**before** that gap in written increasing time, replacing
the last marked interval first and proceeding backwards.
Use (1) of growing column to write each interval as
its scalar $\mu$ times $\rho^{s/N}$ plus the difference.
The difference with $(N-2s)/2$ blank units on its right
costs in Hilbert–Schmidt norm at most
$$
           C\left(R^{-3/16}(1+\log R)^{1/4}
                         +B^3(1+\log R)/r\right).
$$
The remaining powers and intervals have total reciprocal
Schatten exponent $1/2$ because the difference and its
thermal power use $s/N+(N-2s)/(2N)=1/2$. Each remaining
interval costs at most $C B^2$ and each replaced mean
costs a constant. The right blank gap can only grow on
replacement. Trace Hölder and the bounded time
quadratures therefore cost at most $C B^{2(q-1)}$
times the displayed error at fixed offsets. Summing
offsets fits (3). At the last replacement the neutral
trace is $\operatorname{Tr}\rho=1$.

In the resulting product perform each root quadrature
at step $aD$ and restore the offsets. The factors
$D^{-4}$ in (2) follow from the single $a^4$ per
clover pair. The errors of the quadratures again
cost $C a\beta^d\mathcal T(\Phi)$ by boundedness of
the individual projection entries. The equation signs
are precisely the ordered determinant signs in (1).
This proves (3). For a single clover pair one may instead
use [growing pair (1)](wilson_growing_pair_dec22.md)
before any spatial sum. At common side maximum $D$
there are at most $D^8$ choices, with root sum of
absolute weights at most $C D^{-4}$. The pointwise
error costs $C D^3(1+\log R)/R$. Their product is
the claimed $B^7$ bound.

The conclusion concerns the joint coefficients of the
specified raw tags. The fixed positive physical side
$a3^j=1/36$ does not satisfy the growing-column hypothesis.
The regulator mass is still free throughout the cap.
Neither critical tuning nor the full physical local-field
hierarchy of D02–D04 follows from (3).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
