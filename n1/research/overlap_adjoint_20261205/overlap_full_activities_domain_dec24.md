# Input on every compact link array

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C15. Li Botao, operator. OpenAI Codex GPT-6 /root,
24 December 2026 UTC. Use [target §2](overlap_full_activities_target_dec24.md)
at **7ed1dc06aaa91825e2ccaa1c63b22d3d5fcd1c90**.

## 1. Local functions

Use the actual lattice graph. Assign a positive link and an
oriented face to their starting sites. Enlarge supports to
include their vertices. A label on a connected set $X$ uses
only those variables. Include sites carrying fermions and sites
assigned original source tags. Assign a fine tag to its parent
at each grouping. Supports can include connecting paths and
unused sites. They are part of the label, fixed before integration.
Measure a local polynomial by the sum of the absolute coefficient
suprema on the **whole** local compact tuple, with weight
$r$ per current Grassmann slot and $h$ per original source
slot. The variables are independent left tags and fields
in the original order. For gauge derivatives also sum all
ordered left derivatives of orders $0\le l\le k$ with weight
$\rho^l/l!$, including the suprema over the tuple *inside*
the sum. Use three unit quaternion axes per link. Take
$k\ge4$ fixed. Write $\|z\|_{r,h,\rho}$ for this number.
One can retain only order zero for a merely bounded insertion
if not differentiating with respect to its arguments.
The ordered Leibniz rule and coefficient convolution give
submultiplicativity, since a repeated odd variable gives zero.

For a family of labels use
$$
 \sup_x\sum_{\substack{X\ni x\\\mathrm{labels}}}
              e^{s|X|}\|z_X\|_{r,h,\rho}.                           \tag{1}
$$
The sum includes multiplicities. For matrix entries use the
same rooted sum with the spin and color block operator norm
and both endpoints included, summing both endpoint choices.
Scalar and matrix estimates without odd slots omit $r,h$.
In particular every absolute row and column sum is bounded.
For products of matrix families concatenate at the common
site and take the union support. Rooting in one of the two
factors gives an upper bound by its rooted norm times the
absolute weighted row or column norm of the other, summed
over the two choices. This is the product estimate in
[guarded chunks §1](../openai_november_reproduction_20261201/overlap/GUARDED_CHUNK_NETWORK_EXPANSION.md),
blob **076f60f1139c421823687f582f4d9afa046122e6**.

## 2. The density

For the current links $U$ let $P$ run over positive faces.
Use the unit quaternion norm, $|1-U_P|^2=2-\operatorname{Tr} U_P$.
With $V$ the number of current sites, take a constant $v$, a real
scalar family $W$ bounded in (1), a charge-symmetric kinetic
matrix $A$ with $CA$ skew, and a coefficient $d>0$.
The density with respect to the original reference measures is
$$
 \begin{aligned}
 &\exp\!\left[
   vV+W(U)+\lambda^T C A(U)\lambda/2
          -\beta d\sum_{P\ \mathrm{faces}}|1-U_P|^2
       \right]\\[-2pt]
 &\quad{}\times
 \sum_{\mathcal P\ \mathrm{disjoint}}
   \prod_{X\in\mathcal P}z_X
   \prod_{P\notin H(\mathcal P)} q_P
   \prod_{\alpha\notin D(\mathcal P)}
                         \exp[-\beta R_\alpha(U)] .                  \tag{2}
 \end{aligned}
$$
A disjoint family consists of labels with disjoint supports,
including the empty choice. Each selected label carries two
lists $H(X),D(X)$ whose unions are $H(\mathcal P),D(\mathcal P)$.
It omits the displayed factors on those lists, and includes
their full supports in $X$. In particular it cannot omit the
permanent term with coefficient $d$. The $z_X$ are even in the
combined algebra. A source for an odd word carries odd parity.
An odd spectator can equivalently be multiplied on its left by
one independent odd tag and read there after integration.

The $R_\alpha$ are nonnegative finite range quadratic forms
in the imaginary parts of the face quaternions. Their real
symmetric positive semidefinite matrices can depend smoothly
on the links on their supports. Use bounds on the range, number
per site and coefficient derivatives through $k+3$.
Require positivity as a form on **independent** face arguments
at every link tuple. The ordered real gauge derivatives of
$W$ and $A$ through $k+1$ are bounded in (1) at fixed positive
radii, independent of $\beta$. Require the usual gauge and
thermal laws and the real structure of the
[Majorana measure §2](measure_and_chiral.md). For the
fermion integration require a positive lower bound on
$\operatorname{Re}(A+Q^T Q)$, on the entire compact domain
for an inherited reference. Here $\operatorname{Re}$ means
the Hermitian part. This bound is *only on the reference*.

On an inherited level $q_P$ is a smooth function between zero
and one of $\beta |1-U_P|^2/R^2$, one up to argument one and
zero from four on. Here $R$ is the outgoing threshold of the
previous integration. Take a fixed smooth decreasing interpolation,
for instance the normalized integral from the argument to four
of $\exp[-1/((t-1)(4-t))]$ on $1<t<4$, extended by zero in the
integrand elsewhere. Use $R$ larger than the stated next
good-tuple displacement in units of $\beta^{-1/2}$. The
interaction assumption is small (1) for
$$
                    e^{\Delta |D(X)|}z_X,\qquad
                    \rho=\rho_0/\sqrt\beta .                        \tag{3}
$$
Here $\Delta$ is the price of **each** permitted omission
of a positive term during the next integration.
A bound without this weight does not justify unrestricted
deletions. The functions in (2) are supplied on their own
supports. The definition involves no previously integrated
variables or inverse to a blocking map.

At the first input $v=6(\beta+\log w(1))$, $W=0$,
$d=1/2$, $q_P=w(U_P)/w(1)$, $R_\alpha$ absent and
$A=D_m$ on the original collar. The smooth first $q_P$
is treated as a local factor throughout. Off this support
use the guarded extensions of the *integrated* first matrices
given below. Only the first lift on the collar is required.
The original tag exponential factors by sites. Expanding
each factor as one plus its deviation gives a disjoint gas
on singletons with no omissions. At a site
$$
     \|e^{\eta^T\lambda}-1\|_{r,h,\rho}
                 \le (1+hr)^{12}-1 .                               \tag{4}
$$
The orientation and prefactor are unchanged. In particular
$vV$ restores exactly the six positive Wilson constants
and the six factors $w(1)$ per incoming site.

## 3. Joining

We use the following quantitative form of the elementary
connected expansion. Suppose primitive labels have positive
majorants $w_X$ and at any site
$$
    \sum_{\substack{X\ni x\\\mathrm{primitives}}}
                      w_X e^{(s+2u)|X|}\le u/4,\qquad 0<u\le1.      \tag{5}
$$
Form unions of distinct labels joined by support intersection.
Internal restrictions are permitted, provided that disconnected
components can be chosen independently and that unpacking is
unique with multiplicities. Assign the product of majorants
to each union. The rooted sum with exponent $s+u$ is at most
$u/4$. Indeed root at one label containing the site, select
a deterministic spanning tree and overcount the children by
unordered sets, allowing the exponential generating series
with repetitions. A bound $u$ on child sums gives a multiplier
at most $\exp(u|X|)$ at a parent. The bound follows by iteration
from zero. Integrations on the union may replace the product
provided its norm is bounded by this majorant. Use sums over
finite labels first, then absolute convergence.

For an ordinary disjoint gas with these union bounds and
**no omissions**, its logarithm has rooted sum at most $u$
at exponent $s$. In the connected graph expansion the
absolute alternating edge sum is bounded by the number of
spanning trees. In fact order the edges and partition by the
Kruskal tree. Non-tree edges are allowed precisely when
later than all edges on the corresponding tree path. Summing
over these subsets cancels or leaves one signed term.
The same child estimate now uses the remaining exponent $u$,
including tuples with repeated polymer labels and the factorial
in the logarithm expansion. This proves the logarithm identity
initially at zero fugacity and then through one by absolute
convergence with slack. For a real scalar body its exponential
is positive there. This argument applies below on an open
small-curvature region. Formula (2) itself is used elsewhere,
including at densities of zero body.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
