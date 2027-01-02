# Contacts incident on an auxiliary slot

## The norm of a missing line

In [the left-source formula](births.md) use $\Xi$ for
the invariant test of [the complete pairs](variation.md)
to distinguish it from the equation sources. For a row
$f=F_p C^{-1}$ of fixed chirality $\sigma$, put
$e=f B_t^T$, $e'=\bar e J$. Then

$$
 \|(e\zeta)T\|^2
       =\|T\|\,\langle\Xi,\sigma(e\zeta)(e'\zeta) T\rangle .
$$

For unit $e$ make it the first coordinate in a paired
orthonormal basis at the output, preserving both
signed skew forms. Let $P_0,P_1$ be the two nonnegative
complete sums without or with this line. The sums of
squares with zero, one and two line coordinates are
$P_0^2,2P_0P_1,P_1^2$ by varying its strength. The two
single sums coincide by the paired antiunitary on all
coordinates. Wedging the first coordinate thus keeps
$P_0^2+P_0 P_1$, and the completed test reads $P_0$.
Scale back, including the zero case.

For a local column the paired row equals $\bar f J B_t^T$.
Acting on the incoming ket by $f X_{\rm op}^\dagger$
multiplies its polynomial on the right by the corresponding
linear source. Indeed in a word of length $k$ the sign
for coordinate $i$ in position $s$ is $(-1)^{k-s}$
by commuting from the right, with the remaining adjoint
annihilating the bra. Since the incoming polynomial is
even, the completed test is obtained before substitution
with the reversed order
$\sigma(\bar f J X_{\rm op}^\dagger)(f X_{\rm op}^\dagger)$.
Both insertions have charge $-\sigma$. These adjoints
use the third raw list of [the ordered comparison](frame.md),
with removal on plus and creation on minus. The two
directions anticommute, and an ordered contraction with
a later list uses exactly its original order. Changing
the open end this way leaves the send count and all
direction estimates unchanged. There is no neutral
nonempty subset modulo $2h^\vee$ on the simple cover,
since $h^\vee\ge2$. Thus even the packing terms in
the regional projection cannot emit a number for these
degrees. For a sum of components apply the norm bound
one simple orbit at a time.

At degree $p=1,2$ the per-anchor bound after $r$ steps
is $Q^{2p-1}a^{3p/2} M_{N-r,N}^{3p/5}$ with polynomial
$Q=C(1+y)^C$. The first step follows from [the held
stencil](moments.md) with coefficient $a^{3/2}$.
For the next steps count the children in [the linear
bound](columns.md), obtaining $C_j R^{1/2}\le R^{3/5}/2$
in odd parity and $C_j R\le R^{6/5}/2$ in even parity.
The quadratic forcing fits the extra $Q$. At $t$ the
bounds are $Q a^{9/10}$ and $Q^3 a^{9/5}$ times fixed
constants. Thus a joint term or two separate entries in
the completed test cost at most
$e^{C A_t}(V_t+V_t^2)Q^3 a^{9/5}$ in reference units.
Schwarz with the missing-line identity and the unmarked
estimate gives

$$
 \mathcal Z_{\rm ref}^{-1}\int\|(e\zeta)T\|\,d\mu
                                      \le C a^{4/5}
$$

for a local row.

## Single-root paths with possibly concentrated coefficients

For this paragraph allow arbitrary weights $c_x$ on the
endpoints at a single root and width with
$\sum_{\substack{x\\\mathrm{sites}}}|c_x|^2\le1$.
Use $d|\rho_t|=\|T\|d\mu/\mathcal Z_{\rm ref}$.
The column sum estimate in [the bond calculation](bonds.md)
gives $C a^{62/25}$ at the moving stop, since
$M_{t,N}=1/(a n_0 H_t)$ and $5/2-1/100>62/25$.
At fixed auxiliary arguments each column sees fine
links only in the first determining box about its
endpoint. Its diameter $C'_{J_N}$ is below
$D_*=\lceil a^{-1/20}\rceil$ after delay.

Bound $\int\|e\|^2 d|\rho_t|$ by summing over a
complete orthonormal basis of **root colors**, keeping
a scalar spin profile fixed. To justify this step,
decompose a variable color profile in that basis,
use the squared triangle inequality with a factor $d$
and enlarge each positive square to its trace on
the same spin profile. The latter has squared budget
at most one. Now in the pair expansion at $x,x'$ any
common prefix rotation cancels, even with the matrix
$B_t^*B_t$ between the transported ends. This follows
from inserting the sum of the outer products of all
root color vectors, which is the identity.

At distance at most $100D_*$ the neighbor count
and $2|c_x c_{x'}|\le |c_x|^2+|c_{x'}|^2$ cost
$C K'_t a^{-1+124/25}D_*^4$. For monotone paths at
larger distances take the longer path. If a point of
the shorter one lies within $10D_*$ of the longer
endpoint, its remaining length is at most $40D_*$
by the sum distance from their common root. This
contradicts separation. Hence the part from $D_*$
to $2D_*$ steps back on the longer path can use
[the smoothing estimate](smoothing.md) with the first
range for one and no additional site, avoiding both
endpoint columns. Work on the fixed common lift with
spans below half the period.

For descending paths let $u$ be the child side at
the first differing digit. All common ancestors have
canceled, including the incoming trip to that center.
Pick the first differing axis. For direct orders take
the band below the larger digit boundary. For the
centered path take the band below $u$ if the smaller
digit is zero and below $2u$ otherwise. In the first
case the smaller digit crosses backwards, in the
second the larger crosses forwards. For $u>200D_*$
use the interval between $2D_*$ and $3D_*$ below that
boundary after excluding $15D_*$ layers on the upper
side of the child immediately below the boundary.
The whole descendant path in that child stays at least
one third of the endpoint gap from the face, by the
[first digit below two](means.md). Thus this is a
single traversal away from both endpoint columns.
In either geometry the Haar mean vanishes. Insert
$\Xi$ in the smoothing result to read the variation
and absorb its norm in $K'_t$. The unrestricted sum
on good pairs costs $C K'_t a^{-1+124/25} a^8 n^4$.

One cannot charge a layer probability directly to
the weights $c_x$. Use the following operator bound
on exceptional pairs. At $u\le200D_*$ every row sees
at most $C D_*^4$ such sites in its common ancestor.
For a larger fixed $u$ the matrix of bad pairs is
block diagonal by parent. In one block at least one
endpoint is in the excluded layers in one of four
directions. There are at most $C D_*u^7$ ordered
pairs. The operator norm therefore costs at most
$C D_*^{1/2}u^{7/2}$ by the Hilbert–Schmidt norm.
Sum geometrically over $u$. Together the estimates give

$$
 \int\|e\|^2 d|\rho_t|\le C K'_t a^{-1+124/25}
       (D_*^4+D_*^{1/2}n^{7/2}+a^8 n^4)\le C a^{2/5}.
$$

Indeed $-1+124/25-1/40-7/2=87/200>2/5$.
Two distinct roots at a given width have zero cross
integral by their independent rotations, since the
output rotations cancel in the inner product. Apply
the squared weight budget there and Schwarz across the
$O(1+\log n)$ widths. The finitely many other rules
and ray anchors use the triangle inequality. Since
$\|(e\zeta)T\|\le\|e\|\|T\|$, this proves the weaker
common bound $C a^{1/6}$ on the first integral for
all rows, also after adding chiralities.

## Simultaneous restoration

Write $\widetilde{\mathcal Y}$ for the restored reading
of [the left-source formula](births.md). The same
estimate below holds for keeping only a subset of the
equation rows in the restoration. By [the fitted wave](fit.md)
and the increasing schedule,

$$
 \sum_{\substack{t\le s<N\\\mathrm{steps}}}|z_s|
   \le C S_y(1+\log y),\qquad
 \|B_t\|\le C\sqrt a\,\exp(C S_y(1+\log y)).
$$

Indeed $C_j/R$ is bounded by the pre-ratio choice and
$x_s$ increases by at least $B_g\log3$. Before the
wave the row and column sums in spatial block norm
are bounded by $R^{3/2}$ and $R^{-5/2}$, respectively.
Apply Schur and absorb $(n_0 H_t)^{1/2}$.
Deterministically $\|v_p\|\le C\sqrt y$ by Schwarz
over widths, with the same bound on local columns.
Let $m=4dV_t$ and
$P_*=C_R(1+m+y)^2 e^{C S_y(1+\log y)}\ge1$.
In coefficient norm using operator norm on exterior
multiplication, the first exponent term of the restoration
costs at most $P_*$, the other two together at most
$aP_*$. Use the vector length on a linear form and
the sum of absolute entries on a two-form. Every
power consumes at least one output slot. The full
exponential therefore costs at most $(1+2P_*)^{m+1}$,
with an additional $a$ when using either of the last
two terms.

By the deterministic skew Gram bound,
$\|Z_c\|_r\le e^{C_R\sqrt y}$ after increasing $C_R$.
The logarithm of the product of these bounds with
$e^{C'A_t}K'_t$ divided by $y$ tends to zero, since
$V_t\le C(1+\log y)^{1/25}$. First apply the whole
restoration to $\mathcal Y_t-Z_c T$. On $Z_cT$ retain
the extra $a$ for the last two terms. For the first
term alone use the integral of the exponential derivative,
apply its linear factor directly to $T$, and pay the
proved $C a^{1/6}$ summed with the radii. Consequently

$$
 e^{C'A_t}\mathcal Z_{\rm ref}^{-1}
    \int\|\widetilde{\mathcal Y}-\mathcal Y_t\|_r\,d\mu
                       \le C_R a^{\epsilon/4}.
$$

This includes the output-output contact and imposes
no conditional inverse on an individual history.
