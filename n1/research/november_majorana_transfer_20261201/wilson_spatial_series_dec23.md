# Raw Wilson electric sources at all fixed orders on a physical cell

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana
C14 and C18 at D02–D04 and E10. Li Botao, operator. OpenAI Codex
GPT-6 /root, 23 December UTC. [Base](wilson_spatial_sum_target_dec23.md).
Use [displacements (1)–(5)](wilson_spatial_half_dec23.md).

## 1. A counting norm with no loss per spatial site

Use either domain of displacements §1 with its prescribed
spatial forests. Take a lifted interval of $M$ times, including
one extra slice at each end of the support of the fields.
Take $M<N-1$. Bring every root at time $t$ to the **same
initial time** by the vertical path at that root, inside the
interval. Follow the spatial path only at the destination
time, as seen going from root to insertion. The forests may
vary with time. Work first in temporal gauge on the interval.
For real adjoint covectors $f_{t,i}(y)$ at the corresponding
initial roots, use
$$
 Y(f)=\sum_{\substack{t,y,i\\{\rm times,\ spatial\ sites,\ axes}}}
     f_{t,i}(y)\operatorname{Ad}(P_{t,y})F_{0i}(t,y)/g,\qquad
 \|f\|^2=\sum_{t\ {\rm times}}\|f_t\|_2^2 .
$$
Here $P_{t,y}$ is the spatial product to $y$ from its root.
The norm includes all the color components with their given
metric. Let $I$ contain the spatial roots that can occur
and both endpoints of every bond with $d_{t,e}\ne0$ from
displacements (1), over all the profiles. Require
$$
             M\big(1+\log(1+|I|)\big)\le C_0 N .                   \tag{1}
$$
In particular $M\le C\sqrt N$ and $|I|\le C N^p$ suffice for
any fixed $C,p$. Only the supports, not the full volume of
the long cylinder, enter here.

In the original signed integral normalized by $Z_1$, allow
a product $O$ of bounded spatial multiplications and $l$
original ordered gluino rows, taken on their respective
slices. Allow the rows to depend on their own real spatial
links, using their full site-spin-color counting norms.
Write $M_O$ for the product of their supremum norms and those
of the multiplications. Under the joint action on links and
Fock space require the slice insertions to transform as
components of tensor products of site representations with
total doubled spin at most $k_O$ over the interval, supported
in $I$. This allows sums of terms carrying those types at
different sites, with the norm on the **summed** rows or
multiplications. More precisely require the linear span
under rotations of each slice insertion to use only lists
with sum of labels at most its assigned part of $k_O$.
Site-invariant multiplications cost no charge. A single
transported row costs two at the root by equivariance.

For any fixed degree $q$ and common choice of spatial
forest on each slice,
$$
 \boxed{\displaystyle
 \left|\left\langle O\,Y(f_1)\cdots Y(f_q)\right\rangle\right|
 \le C_{J,A,C_0,q,l,k_O}\,M_O
                      \prod_{\nu=1}^q\|f_\nu\| .}                   \tag{2}
$$
Complex profiles are allowed by multilinearity. All four
leaves are retained without any curvature subtraction. The
constant is independent of the diameter of the forests and
of the number of temporal or spatial coincidences. In
domain 2 these are transverse electric fields with independent
roots in distinct $x$ layers.

## 2. The two changed arguments of a kinetic kernel

It suffices first to take one real profile with $\|f\|=1$.
For a complex scalar $s$ put $z=s/(2\sqrt\beta)$ and change
the successive kernels to
$$
            K_t(s)=K(F_{z,t}U_t,F_{-z,t+1}U_{t+1}).
$$
Use the substitutions of displacements (1), identity on
unmarked slices. The remaining temporal gauge fixing is exact.
Rotate site variables and the Fock spaces using the temporal
links successively from the initial time, retaining the
neutral Gauss projection outside the interval. In particular
the projected trace is not replaced by a trace with free
boundary data. The physical spin seam can be put outside.

For positive spatial bond $e$ let $L_{t,e}(s)$ denote the
corresponding log kernel ratio, defined by subtracting
the two exponents. By [the square (3)](wilson_spatial_square_dec23.md)
and linearity in each generator, the sum of $L'_{t,e}(0)$
is exactly $Y(f)$. Thus
$$
 \begin{aligned}
 e^{sY(f)}\prod_{t\ {\rm transitions}}K_t(0)
     &=\exp\!\left(\sum_{t,e\ {\rm transitions,\ bonds}}
                     R_{t,e}(s)\right)\prod_{t\ {\rm transitions}}K_t(s),\\
 R_{t,e}(s)&=sL'_{t,e}(0)-L_{t,e}(s).
 \end{aligned}                                                       \tag{3}
$$
All $R_{t,e}$ start in degree two. In particular a mixed hit
of the two neighboring displacements occurs in the remainder.

At degree $n\ge2$ expand each of the four ordered exponential
legs on this plaquette. Split the fundamental indices between
the two times. This expresses the coefficient as a sum of
products of one multiplication on each of these **real**
slices. The sum of products of supremum norms is at most
$$
   C\beta\,\frac{(C(d_{t,e}+d_{t+1,e})/\sqrt\beta)^n}{n!}.
$$
Indeed the generators on each leg have norm half the
corresponding covector length, all old products have norm
one, and the four indices of the two remaining matrix
entries cost a fixed factor. For $|s|\le1$ the sum over
powers and all transitions and bonds is at most
$C|s|^2\sum_{t,e} d_{t,e}^2\le 4C|s|^2$. In the exponential
in (3) retain terms of total degree at most $q$, with the
usual factorial denominators. Their product-norm majorant
on this disk is bounded by $\exp(4C)$, independent of the
cutoff. Every term has at most $\lfloor q/2\rfloor$
plaquette occurrences. No bound using the number of possible
positions of those occurrences is taken.

## 3. Which charges can pass a cut

Expand (3) through degree $q$ before estimating. A matrix on
one side of a separated plaquette transforms by the two
endpoint fundamentals, and by one root adjoint per generator
hit. To see this, apply a site rotation to each path product.
All internal rotations cancel. In
$P_{t,y}^{-1}(-{\rm i}f_{t,i}(y)\cdot\sigma/2)P_{t,y}$
the rotation at $y$ is absorbed by the corresponding end of
the bond and the rotation at the root acts on $f$. This
also works for an inverse occurrence and for a product of
noncommuting generators on the two sides of a tree edge.
The two separated matrices together therefore use at most
four endpoint fundamentals in addition to those root hits.

Split every changed $K_t(s)$ at the kinetic midpoint by
the half kernel identity at its two independent arguments,
as in displacements §4. Differentiating a half of degree
$n$ adds at most $n$ root adjoints under rotation of its
input and output together. This follows from the same
covariance and from equivariance of the unchanged half.
The neutral exterior gives a starting invariant vector.
A map transforming in a list of types sends it, or any
later charged vector, into the tensor product of the
incoming types with the map's types. The upper spin bound
for this tensor product adds the doubled spins. Consequently
at every interior kinetic midpoint the exact projection
$P_{\le k}$ of displacements §5 with
$$
                 k=k_O+2q+4\lfloor q/2\rfloor
$$
leaves all coefficients through degree $q$ unchanged. This
uses the **total** degree, counting the derivatives in both
(3) factors. The same statement follows for the trace by
resolving the neutral exterior on invariant vectors. No heat
density is inserted into this coefficient identity. We may
now estimate a new projected analytic function without
truncating its displaced halves. Its coefficients above
degree $q$ need not equal the original ones. At fixed
lattice all these
Taylor operations are valid by the compact convergence of
the half kernels.

## 4. The spatial center and the full word

Let $W,\ell$ be the real auxiliary lift and log scalar
of square §3. On a slice with a gluino insertion use the
middle matrix of [the coherent lift (1)](wilson_thermal_lift_dec20.md),
including **all** rows at that time. Its norm costs at most
$C_J$ per row times the row norms, and the same lift works
at coincident positions. Keep this matrix, all ordinary
multiplications and every separated remainder at the original
real arguments. To put the two changes on the adjacent halves
use
$$
   (C_{-\bar z,t}WK^{1/2}P_{\le k})^\dagger,\qquad
                 C_{z,t}WK^{1/2}P_{\le k}
$$
on the incoming and outgoing sides respectively, with the
neutral projection at the exterior. Between them multiply
also by
$$
 \exp\!\left(
 \ell(U_t,Y)-\tfrac12\ell(F_{-z,t}U_t,Y)
             -\tfrac12\ell(F_{z,t}U_t,Y)\right).                    \tag{4}
$$
Here $Y$ in $\ell$ is the auxiliary link array. These
factors cancel exactly to give the original $v w$ at the
center. The Fock factor depends only on $Y$.
The linear terms of (4) cancel, and differentiating twice
at fixed original directions as in displacements §4 bounds
its modulus by
$\exp(C_J\beta |z|^2\sum_e d_{t,e}^2)$ throughout $|s|\le1$.

Apply Schatten Hölder with exponent $2N$ on the $2N$
halves. Each exterior half keeps the neutral Gauss
projection, so its $2N$ norm is exactly $Z_1^{1/(2N)}$.
Use displacements (3),(5) on at most $2M$ others. Dividing
by $Z_1$ leaves, apart from the ordinary row and product
norms, a factor at most
$$
 \left(A e^{C_k+H_1}(1+|I|)^{4C_k/3}\right)^{M/N}
              \exp\!\left(C_J |s|^2\sum_{t,e}d_{t,e}^2\right).
$$
This is bounded on the disk by (1). Sum the remainder
majorant from §2. Cauchy's formula on the unit circle
now gives (2) for $q$ repeats with a factor $q!$. For
unit real profiles polarize by evaluating the homogeneous
polynomial on the signed sums of the $q$ profiles, using
the product of their signs and dividing by $2^q q!$.
Those sums have norm at most $q$. Rescale each nonzero
profile and split into real and imaginary parts if necessary.
The argument uses a common forest so that each of those
sums uses a single substitution at every slice.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
