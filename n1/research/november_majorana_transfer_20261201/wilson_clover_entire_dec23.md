# The entire local Wilson hierarchy on the whole mass search

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270).
Wilson–Majorana C14, C18, D01–D04, D06, D07 and D10.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use [volume (1)–(4)](wilson_clover_volume_dec23.md) through
**bdbb2becaca6e68fc064dd03c57925445e6e8523**.
In particular $|m|\le1/2592$ and the signed denominator is
$Z_1$. All convergence below is uniform in that mass,
including masses that depend on the volume and spacing.
There is no assumption of a solution to a Ward equation.

## 1. The common series

Take any finite or countable list of the following labels,
using a fixed compact support and fixed bounds on profiles,
spin matrices, lattice displacements and path lengths.
All plane labels are increasing. For a site $x$ write
$Y_p(x)=F_p(x)/g$ and transport a column at $x+z$
back to $x$ by the adjoint matrix $T_z(x)$ of a fixed
translated path. Allow the zero displacement and identity
path. Spin profiles $f_i$, scalar profiles $b_j$ are
evaluated at $ax$. Use the following site factors,
summed over all sites, and the charge matrix $C$ of
[the physical current (2)–(5)](../stage30_20261124/wilson/ward/current_and_ward.md),
blob **05529a8a27a14f7d99d927dc5f1daac5a51e85f5**.
$$
 \begin{array}{ll}
 \text{equation }i&
 a^{3/2} f_i^T\big[(T_{z_i}Y_{p_i}(x+z_i))\cdot(D_W(m)\lambda)(x)\big],\\
 \text{ordinary }j&
 a^{5/2} f_j^T[Y_{p_j}(x)\cdot\lambda(x)],\\
 \text{scalar }l&
 a^4 b_l\,Y_{p_l}(x)\cdot T_{z_l}Y_{q_l}(x+z_l).
 \end{array}                                                        \tag{1}
$$
The dot uses the adjoint metric. Keep the exact quadratic
equation correction at the actual links. Use exterior
equation and ordinary tags $\xi,\zeta$ on the left in that
order, and commuting scalar sources $y$ with the usual
exponential factorials. Denote by $Z$ the corrected series
including the gauge integral but before division. The norm
$\|\cdot\|_r$ sums **absolute values of the integrated
coefficients**, weighted by their nonnegative label radii,
including each repetition. Allow total radius at most $R$.

Use the one-color linear clover covariance
[$K(p,q;z)$ in (1)](../overlap_adjoint_20261205/overlap_edge_clovers_dec23.md),
blob **4ad99cdf9a9acfa936ddf223a5d45a1918927f6f**.
Its Wilson derivation is [raw contact (1)](wilson_raw_contact_dec22.md).
Set
$$
 \begin{aligned}
 M^*_{ij}&=3K(p_j,p_i;z_i)
           \int f_i(X)^T C^{-1} f_j(X)\,d^4X,\\
 u_l^*&=3K(p_l,q_l;z_l)\int b_l(X)\,d^4X .
 \end{aligned}
$$
For bounded Lipschitz profiles with common bounds we obtain
$$
 \boxed{\displaystyle
    \left\|\frac{Z}{Z_1}
      -\exp\left(-\xi^T M^*\zeta+
                \sum_{l\ {\rm scalar\ labels}}y_l u_l^*\right)
                         \right\|_r\longrightarrow0 .}             \tag{2}
$$
For arbitrary bounded deterministic profiles replace the
integrals by the corresponding $a^4$ site sums.
In (2) the matrix is multiplied in the displayed order of
the exterior tags. In field order with $k$ equations first
and $k$ ordinary fields the result is
$(-1)^{k(k-1)/2}\det M^*$ on these labels, times the
product of the indicated scalar means. Other counts
give zero in the limit. This all-degree statement
allows temporal clovers on **both** sides of a contact.
The polar factor and the macroscopic paths of
[mixed (1)](wilson_clover_mixed_dec23.md) are outside (1).

At fixed links the change of variables of [equation
distributions (3)–(6)](wilson_equation_distributions_dec07.md)
removes the equation block and supplies the negative mixed
exponent with entries
$$
  a^4\sum_{x\ {\rm sites}} f_i(ax)^T C^{-1} f_j(ax)
                  Y_{p_j}(x)\cdot T_{z_i}(x)Y_{p_i}(x+z_i).
$$
This is one of the scalars in (1). The identity holds
for the original undivided minors even at a singular
matrix. Thus it suffices to treat $p$ ordinary labels
and $q$ scalars, counting each contracted pair as one
scalar. The absolute weight sums cost at most
$R^p(R+R^2)^q/(p!q!)$ before estimating their joint
reading. Indeed expand the mixed and scalar exponentials
together before integration, allow all ordered choices
for their $q$ factors and drop the exclusions in the
upper bound. For the remaining ordinary subset use the
elementary symmetric function bound. No cancellation
between two different contractions is needed.

## 2. Summing the collisions in this norm

Remove one factor $a$ per independent time in (1).
Every spatial profile now satisfies the bounds of volume
§3 up to fixed constants. Let $n=p+q$. Place a fixed
symmetric interval of $s$ sites at every center time
covering the entire insertion with both ends of its
transitions. Use $s$ odd and common to all labels.
Join labels at shorter cyclic distance less than $s$.
Call a label isolated if it has no neighbor in this graph.
Write $p',q'$ for the nonisolated counts of the two
types and $h=p'+q'$.

For each isolated label use volume (4), costing $C$
in the normalized interval norm $N/s$. For each connected
group of at least two labels take its whole union of
occupied slices. This is a consecutive interval, possibly
the whole circle. Use [crowded (2)](wilson_clover_crowded_dec23.md)
in the enlarged range of volume §2. Distinct groups
have disjoint intervals. Their exterior cuts are neutral
since every occupied transition has both ends included.
Hölder with the exact unmarked powers therefore bounds
the reading at these times by
$$
                   C^n\beta^{p'/2+q'}\sqrt{p'!}.                    \tag{3}
$$
Here we used that the product of factorials of the
ordinary counts in the groups is at most $p'!$.
If one group wraps, cyclically choose the cuts for
the bound with the actual fermion signs. In the full
circle case apply crowded (2) to the closed trace.

For a specified nonisolated subset with $h\ge2$ the
total time weight is at most
$$
                    C^n h^h a^{h/2}.                               \tag{4}
$$
Indeed select a rooted spanning tree on each component
and encode a root by itself as parent. There are at most
$h^h$ parent lists and at most $h/2$ roots. Each root or
isolated time has at most $C/a$ choices, and each child
at most $2s-1$ once its parent is fixed. Multiply by
$a^n$. For $h=0$ use $C^n$.

For $n\le K_0=\lceil a^{-1/2}\rceil$ choose the two
nonisolated subsets in (3) and sum with the factorials
of §1. The isolated factors cost at most $e^{C_R}$.
For fixed $p',q'$ the remaining majorant is
$$
 \begin{aligned}
  \frac{C_R^h\beta^{p'/2+q'}\sqrt{p'!}\,h^h a^{h/2}}{p'!q'!}
   &\le C_1(R)^h
      \big(\sqrt{a\beta h}\big)^{p'}(\sqrt a\,\beta)^{q'} .
 \end{aligned}
$$
Indeed $h^h/(p'!q'!)\le(2e)^h$ and
$\sqrt{p'!}\le h^{p'/2}$. Both bases tend uniformly
to zero since $\beta\sqrt a\to0$. Summing the geometric
bounds over $h\ge2$ costs at most $C_R\beta\sqrt a$.

For $n>K_0$ use crowded (2) directly on the full product
and the time weight $C^n$. At fixed $p,q$ the bound is
$$
 \frac{C_R^n\beta^{p/2+q}}{\sqrt{p!}\,q!}
     \le C_2(R)^n(\beta/n)^{p/2+q}.
$$
To see this multiply the factorial expression by
$\sqrt{p!}/\sqrt{p!}$ and use $n^n/(p!q!)\le(2e)^n$.
Here $\beta/n\le\beta\sqrt a$ and $p/2+q\ge n/2$.
The sum over these $n$ and their $n+1$ splittings
tends to zero. This proves a uniform bound at each
radius, and the entire integrated contribution with
a collision tends to zero. We made no bound of the form
$C_n$ inside an infinite series.

## 3. Independent times

It remains to compare at fixed $n$ with all labels
isolated. The other degrees can be made uniformly
small by the same proof at twice the radius. Omit
tuples at mutual cyclic distance below
$\lceil a^{-1/2}\rceil$ for a pair. On the isolated
tuples this costs at most $C_n\sqrt a$ by (3) and
counting. The same omission including the collisions
is allowed on the product of scalar means. The empty
word is exact.

Use $\rho$ and $M$ of volume (4). For each remaining
mark subtract $u\rho^{s/N}$ with its own mean $u$.
For two or more marks first expand the one after a
longest blank interval. In the term with the centered
mark $M_c$, choose $v$ the smaller of the next blank
length and $\lfloor N/3\rfloor$. Then $v,N-2s-v$ both
diverge. With $\theta=1/(2n)$, three-lines gives
$$
 \begin{aligned}
 \|\rho^{\theta(N-2s-v)/(2N)}M_c
                   \rho^{\theta v/(2N)}\|_{p_\theta}
 &\le \|M_c\|_{N/s}^{1-\theta}
    \|\rho^{(N-2s-v)/(2N)}M_c\rho^{v/(2N)}\|_2^\theta=o(1),\\
 \frac1{p_\theta}
 &=\frac{s}{N}+\theta\,\frac{N-2s-v}{2N}
                                   +\theta\,\frac v{2N}.
 \end{aligned}                                                       \tag{5}
$$
The family uses the indicated two powers with a complex
parameter in place of $\theta$. Imaginary powers are
unitary on the support. The longest gap has at least
$N/n-s$ steps, enough for the left power. The right
one fits by the choice of $v$. The reciprocal exponent
identity is exactly the transfer length consumed, so the
rest of the trace is bounded by Hölder and volume (4).
In the mean term absorb the interval into the adjacent
blank powers. Repeat on the shorter list, using the
single mean at its last step. The signs of collecting
the original ordering matter only for terms containing
odd rows, whose mean is zero. We obtain the product of
scalar means up to uniform $o(1)$ and zero up to the
same error when there is an odd mark.

Volume §3 evaluates each scalar mean by the translated
linear clover covariance with unchanged color factor three.
Sum the time weights. Uniform quadrature on bounded
Lipschitz profiles gives (2). The preceding estimates at
twice the radius give $C_R2^{-b}$ for the sum beyond
original degree $b$, counting a mixed pair twice.
They pass to countable lists by exhaustion and to every
sublist. At any fixed degree a smooth joint test follows
by the Fourier argument of [slice limits §5](wilson_slice_limits_dec23.md),
blob **55791a79210a70baab50a8119882662e82e1a2d0**:
the bounded-profile comparison applies to each product
of modes, and the absolute tail is uniform on the
stated balls of derivatives. Restrict to the chosen
pair diagonals before the final integration.

## 4. Volume order, covariance and reflection

At $\beta=4\log(1/a)$ keep the mass fixed over the
ambient periods at each spacing. For each sufficiently
small fixed spacing the estimates in §2 are uniform over
the periods. In (1) of volume, $N\ge 1/a$ and the choice
of $\beta$ ensure this uniformity for the static charge,
box and support estimates: a sequence violating eventual
uniformity as $j$ increases would itself obey that domain.
At a fixed spacing, extract a common increasing-volume
subsequence of the bounded readings on a countable list
of compact tests, including conjugates, products, reflected
words and sublists. The radius tail extends it to the
complete series on this list. The bounded-profile bounds
and the joint Fourier seminorm extend the corresponding
readings at fixed order by continuity. The error in (2)
is uniform in all these sides. Thus every such volume
limit followed by the spacing limit has the same answer
as the joint limit or the spacing limit on sufficiently
large fixed physical cubes followed by increasing the
side. This proves no uniqueness of the volume limit at
fixed spacing.

For zero displacements and identity paths, $K(p,q;0)$
is $\kappa$ times the Euclidean plane metric. Thus (2)
is covariant under translations and the full spin action
on two-forms and spinors of [limits §2](wilson_clover_limits_dec23.md).
For fixed nonzero lattice offsets keep their actual
coefficients. Under coordinate reflections the offset
and its path are both reflected and one gets the two
plane signs in the covariance, by change of variables
in its Fourier integral. No continuous rotation of a
fixed nonzero integer vector is required.

Take positive-time words a fixed physical distance from
both reflection planes. The finite paths, all temporal
leaves and the equation correction have bounded range.
Use the antilinear reversal of [limits §3](wilson_clover_limits_dec23.md).
An internal contact has the conjugate reflected value
by the plane signs just checked and reversal of the
spin contraction. No contact can join the two halves.
For the limiting functional $s$ on words, including
scalar labels, the reflected matrix is therefore
$\overline{s(F_i)}s(F_j)$. The same finite-cutoff forms
are bounded below in real part by
$-o(1)(\sum_{i\ {\rm words}}|c_i|)^2$ on any fixed list
with coefficients $c_i$, by (2). The quotient generated
by these words and the unit has dimension one. All these
claims concern the original integrated coefficients.
Absolute variation of marked singular-value lists and
macroscopic transport on the full mass cap remain open.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
