# Signed sum over an entire spatial tree and a physical time interval

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201, Wilson–Majorana C14,
D01–D03. Li Botao, operator. OpenAI Codex GPT-6 /root,
23 December UTC. [Input and task](wilson_spatial_sum_target_dec23.md).
Use [the square calculation (1)–(4)](wilson_spatial_square_dec23.md).

## 1. Sums with a common temporal stem

Use a time interval of diameter at most $N/2$ on the lifted
torus. At every time $t$ use a spatial tree at that time
with root at the same spatial position $o$. Bring its open
index to the initial root along the vertical line at $o$.
Thus on the interval in temporal gauge the root direction
$n$ in the square calculation is a single deterministic unit
vector. Denote the instantaneous sum there with real spatial
profile $f_t$ by $Y_t$, and put
$$
    Y_*=\sum_{t\ {\rm times}}Y_t,\qquad
    \|f\|^2=\sum_{t\ {\rm times}}\|f_t\|_2^2 .
$$
In particular the spatial trees may be the full time-slice
ternary trees of arbitrary side. This path first traverses the
entire time stem and then the spatial tree. A digit path with
some of its spatial steps at earlier times requires a further
estimate.

On the cube of square §1, with **no condition** on the
other spin signs, suppose that the spatial trees are translates
in time of the same tree and $f_t=u_t f_0$ for nonnegative
real numbers $u_t$ and one real profile $f_0$. Then
$$
                   \boxed{\langle Y_*^2\rangle\le C_J\|f\|^2.}       \tag{1}
$$
In particular take $N=36b^2$, $b=3^j$, $a=1/(36b)$,
$\beta=4\log N$, any $|m|\le1/2592$, and a single spatial
axis with $f_t=b^{-2}$ in the whole $b^4$ cell and zero
elsewhere. The signed raw electric pair with color contracted
and divided by three and with this choice of paths is bounded
above by $C_J$, since $b^4(b^{-2})^2=1$. The result includes
the terms on the same transition. It does not give a lower
bound at an arbitrary signed mass.

Without either restriction on trees and profiles, (1) holds
also in the following two domains.

* Use the cube of [energy (1)–(4)](wilson_electric_energy_dec22.md),
  blob **7c427075dc1297228c3d613015f9f98ae844956c**,
  with $\log(Z_2/Z_1)=o(N/\beta)$, $|m|\le1/2592$.
* Use [the cylinders (1)](wilson_electric_cylinder_dec23.md),
  blob **91a1fc1746c063e6edbc2cfc95dd08a2c182e070**, at
  every $|m|\le1/2592$. The union of all spatial supports,
  their neighbors and the vertices of the paths used is
  contained in at most $C N^p$ sites for fixed $C,p$.
  Extend the individual trees arbitrarily elsewhere. The
  constant in (1) allows $C,p$ and is independent of the
  long spatial period.

## 2. Keeping the mixed contact

Use temporal gauge on an interval containing both neighboring
slices of every marker, with the remaining projection outside.
To implement this gauge rotate each spatial slice and its Fock
space successively by the temporal links, starting at the
initial root time and going both ways. The products on the
stem give exactly the rotated root components. The exterior
site integration retains the neutral constraint. This works
also for two clovers one step apart.

Let $D_t$ be (2) of square on the array $U_t$. For the kernel
from $U_t$ to $U_{t+1}$, write
$$
     K_t=K(U_t,U_{t+1}),\qquad L_t=D_t-D_{t+1},
$$
with zero derivatives on unmarked slices. Then
$2\sqrt\beta\,Y_*=\sum_{t\ {\rm transitions}} L_t\log K_t$.
To expand the square use a common real flow parameter $s$.
In each $K_t$ change its two arguments by the flows $s,-s$
respectively, with the central weights $B$ fixed. The
normalized second derivative of this modified integral
at zero is exactly
$$
          4\beta\langle Y_*^2\rangle+
             \sum_{t\ {\rm transitions}}\langle L_t^2\log K_t\rangle .
                                                                    \tag{2}
$$
The two flow fields in one transition act on independent
arrays. In particular (2) includes $-2D_tD_{t+1}\log K_t$.
As in square §4 the absolute value of the second term in
(2) is at most $C_J\beta\|f\|^2$. For a mixed hit on a bond
$e$ use $2d_{t,e}d_{t+1,e}\le d_{t,e}^2+d_{t+1,e}^2$,
where the $d$'s are those of square (2). The two directions
are at the two ends of the same temporal plaquette. A marked
pair of successive times may carry one extra adjoint along
the stem. Products (1) of the square reference applies with
two adjacent fundamentals and at most this one adjoint.
For a cylinder the same estimate follows by the reachable
trace on the touched sites, with each bounded multiplication
at its actual position, and with at most the two indicated
temporal link entries after fixing the gauge. No summation
over all sites on the cylinder is used.

## 3. The off-diagonal form

Here use $G=WK^{1/2}$ before the projection, and use the
kinetic transfer $G^\dagger G$ and its spatial partner
$\mathcal T=GG^\dagger$ on the enlarged slice. Both
intertwine the site rotations in the corresponding spaces.
For cylinders restrict to invariants outside the set of §1.
This restriction can be used throughout since every operation
commutes with the rotations there. The nonzero eigenvalues
of $\mathcal T$ in each sector agree with those of the usual
spatial transfer by $W^\dagger W=B$. Write $\Lambda$ for
the neutral kinetic transfer and use its $\psi_j,\lambda_j,w_j$
and the enlarged $\Phi_j$ of square §3.

For distinct $t,u$ differentiate one end at each of the two
slices, using the **difference** of its two possible hits.
The central form, on arbitrary vectors of the kinetic cuts,
is that of
$$
                          A_t=2G^\dagger D_tG .
$$
Indeed for two undifferentiated half images $v,w$ before
multiplication by $W$, the first variation is the spatial
integral of
$\langle Wv,W D_t w\rangle-\langle W D_t v,Ww\rangle$,
writing the earlier half on the left. The scalar weight
derivatives cancel in this difference. Integration by parts
gives the indicated factor two. Reversing the convention
negates every $A_t$, with no change to the pair. This works
even for a shared transition by differentiating the two
arguments of its kernel separately. In the trace there are
$|t-u|-1$ unmarked kinetic steps between the two forms.
For two hits on one slice use square §3, with the same
$D_t^2\ell$ contact.

The vector $D_t\Phi_j$ transforms in the adjoint at the
root and is invariant elsewhere. This follows by rotating
(2) of square with $n$ rotated at $o$. Resolve it on an
orthonormal basis of this isotypic space with eigenvalues
$\mu_i$ of $\mathcal T$, including the zero space. Put
$$
      M_{t,ij}=\langle\Phi_i,D_t\Phi_j\rangle,\qquad
      r_{ij}=\mu_i/\lambda_j .
$$
Here $\Phi_i$ denotes the adjoint output eigenvector.
For $k=|t-u|>0$, the two half images and $k-1$ interior
steps give $\mathcal T^k$ between the derivatives. Skew
adjunction at the left endpoint gives a minus sign. The
two neutral end factors give $\lambda_j$, in addition
to the exterior $\lambda_j^{N-k-1}$. For $k=0$ Parseval
includes the zero modes with $0^0=1$. Thus the **whole**
modified second derivative (2) satisfies
$$
  \begin{aligned}
   &4\beta\langle Y_*^2\rangle+
         \sum_{t\ {\rm transitions}}\langle L_t^2\log K_t\rangle\\
   &\qquad=
   -4\sum_{\substack{i,j\\{\rm output,\ input\ states}}}
           w_j\sum_{\substack{t,u\\{\rm marked\ times}}}
                 r_{ij}^{|t-u|}\overline{M_{t,ij}} M_{u,ij}
       -\sum_{t\ {\rm marked\ times}}\langle D_t^2\ell\rangle_s .
  \end{aligned}                                                     \tag{3}
$$
One may take real parts in this identity. The last term
is bounded by $C_J\beta\|f\|^2$ by square §4.

For the first case of §1 every entry in the inner sum is
$u_t u_u r_{ij}^{|t-u|}|M_{0,ij}|^2\ge0$ in the common
spatial frame. This proves (1). In particular for two
identical profiles at distinct times with separation at
least two the electric expectation itself is nonpositive.
At time separation one this sign is asserted only after
including the mixed contact of (2).

## 4. Arbitrary profiles and the ratio above one

For $0\le r\le1$ the matrix $r^{|t-u|}$ is positive
semidefinite. Start with a unit vector and at each successive
integer time multiply the previous vector by $r$ and add
a fresh orthogonal vector of norm $\sqrt{1-r^2}$. Their Gram
matrix has the displayed entries. This includes both endpoints.
In the two additional domains of §1 the positive adjoint
kinetic transfer $T_o$ on the full root isotypic space has
$$
                    \operatorname{Tr}T_o^N/Z_1\le C e^{-cN/\beta}.
$$
The difference from multiplicity traces is the fixed
dimension three. Put $\tau=Z_1^{1/N}$ and take $A_t$ from
neutral to this adjoint. One has
$$
          \|T_o^{1/2} A_t\Lambda^{1/2}\|_{N/2}
                      \le C\beta\|f_t\|_1\tau^2,                    \tag{4}
$$
using the spatial counting one-norm. To see this, the two
extra halves can equivalently be $G$ on the left and
$G^\dagger$ on the right, by their polar decompositions.
In the resulting two full transitions the derivative is
$D_t\log K_+-D_t\log K_-$ as in (3) of square. Expand each
single bond hit into a bounded number of products of spatial
entries at two consecutive times, of total coefficient sum
at most $C\beta\|f_t\|_1$. Use the real enlarged weight
$W$ on the two exterior slices, and $W^\dagger W$ on the
middle one. All spatial multiplications commute with the
pointwise $W$, with its adjoint on the appropriate side.
Thus each term is a product of two unmarked enlarged
transfers and bounded multiplications. Their $N$-norms
are at most $C\tau$ by energy (2) or the reachable trace.
The restriction to sectors is made at the outer ends.
This proves (4).

For positive $\mu_i$ the entries of $A_t$ equal
$2\sqrt{\mu_i\lambda_j}\,M_{t,ij}$ in the paired kinetic
bases. Hence
$$
 \begin{aligned}
 4\sum_{\substack{i,j\\{\rm states}}}w_j r_{ij}^{N-2}|M_{t,ij}|^2
  &= Z_1^{-1}\|T_o^{(N-4)/2}
                  (T_o^{1/2} A_t\Lambda^{1/2})\|_2^2\\
  &\le C\beta^2\|f_t\|_1^2
        (\operatorname{Tr}T_o^N/Z_1)^{1-4/N}.
 \end{aligned}                                                       \tag{5}
$$
This is Schatten Hölder with exponents $2N/(N-4)$ and $N/2$.
On $r>1$ use (5) at both ends by Cauchy–Schwarz, since
$|t-u|\le N-2$. The sum of $\|f_t\|_1$ is at most a fixed
power of $N$ times $\|f\|$. Thus the whole exceptional part
of (3) has modulus at most $C e^{-c' N/\beta}\|f\|^2$.
Together with (2) and the Gram inequality this proves (1).

## 5. Two-sided bounds in a negative mass interval

At $m\ge0$ on the cube the oriented Pfaffian is nonnegative
by the positive scalar Wilson part and continuation, including
zero by continuity. At negative mass in
[the upper interval (1)–(2)](wilson_orbit_signed_dec22.md),
blob **ad47576af8ec47f61224dae4614f1d16bd16342a**,
the total variation of the physical normalized law is at
most $1+O_A(N^{-A})$ for every fixed $A>0$. Its spin
comparison is supplied by [window (1)–(3)](wilson_orbit_window_dec22.md).
In either case, at $|m|\le1/2592$, the absolute-measure
integral of $|Y_*|^2$ is at most $C\|f\|^2$. Indeed
$|Y_*|\le C\sqrt\beta N^2\|f\|$ pointwise, so the cost
of replacing the signed measure by its variation vanishes
in these units. For two different profiles, root paths
and root colors, with any common spectator of modulus at
most one, Cauchy–Schwarz now gives the product of their
counting norms times a fixed constant. Only this step uses
a comparison with the variation of the measure.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
