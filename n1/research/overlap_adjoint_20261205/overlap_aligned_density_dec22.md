# The full thermal terminal density in disjoint tree branches

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap C14 and C18 at D01 and D02.
Human operator Li Botao. OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **c0001bf75afa5c59438854d0cd6b30c7f4a97ce7**.

## 1. Physical scales and the shifted test

Keep the [original physical blocking §§1–3](uv20_exact_blocking.md),
[terminal criterion](terminal_normalization_equivalence.md) and
[terminal response (1)–(5)](overlap_terminal_response_dec20.md).
Use the smooth gauge product $w$ against product probability Haar
$dU$, periodic links and spatial spin, antiperiodic temporal spin,
the massless November adjoint half overlap $D$ with chirality
$\Gamma$, and one positive Majorana. Thus $D$ is normal, of norm
at most one, and $D+D^\dagger=2 D^\dagger D$. Use $N=32b$ with
$b=3^i$, $V=N^4$, and $\beta/\log N$ in a compact positive
interval. Keep **one fixed origin** for the actual $r=12\cdot32^4$
terminal rows $Q=Q_b$. Set
$$
 c_b=(1-b^{-1})/2,\qquad t=(bc_b)^{-1},\qquad
 A=D+tQ^TQ,\quad T_b=c_b^{r/2}|\det A|^{1/2},\quad
 Z_T=\int T_b w\,dU .
$$
Use $M=A^{-1}$ only on $T_b>0$. All probabilities with subscript
top below use $T_b w\,dU/Z_T$, without translating the rows or
dropping a kernel sector. The charge matrix and orientation in
the terminal criterion give this absolute determinant expression
without changing the Pfaffian.

Take fixed $\gamma\ge0$, a fixed $C_0>0$ and set
$$
 \mu=N^{-2-\gamma},\qquad
 \mathcal R=(D^\dagger D+\mu^2)^{-1},\qquad
                \|M\|_{\rm HS}\le C_0/\mu .                         \tag{1}
$$
The last inequality is a test. The first two definitions use a
spectral floor, **not** a change of the gauge law. By the rank
bound on $A-D$ and the singular-value minimax principle,
$$
              \mu^2\operatorname{Tr}\mathcal R\le r+C_0^2 .          \tag{2}
$$
Indeed in increasing order every $(j+r)$-th singular value of
$D$ is at least the $j$-th of $A$. The first $r$ terms cost
one each and the others cost at most $\mu^2\|M\|_{\rm HS}^2$
together. In particular the number of singular values at most
$2\mu$ is bounded by a fixed integer $k_0\ge5(r+C_0^2)$.

Cover (1) by finitely many windows. In $[1,2]$ take $k_0+1$
closed disjoint intervals of fixed positive width with positive
spaces. At least one interval $[s_0,g]$ misses the singular
values divided by $\mu$. Use that interval, the number $k\le k_0$
below it, and the bound (2). Allow nested fixed relaxations
with positive gaps and larger fixed trace bounds. Write
$$
 G=\Gamma D/\mu,\quad J=(1+G^2)^{-1/2}=\mu\mathcal R^{1/2},\quad
 P=\mathbf1_{\{|G|\le s_0\}},\quad
 \widetilde D=D(1-P)+P,\quad p_{\rm hard}=|\det\widetilde D|^{1/2}.
$$
In a relaxed window use its low projection of the same rank
$k$. These operations do not require any separation inside it.
The projection commutes with $D,\Gamma$ by normality and
$\Gamma$-Hermiticity. The hard density includes every singular
slot above the window. Put
$$
             F=T_b^4/(c_b^{2r}p_{\rm hard}^4)
                       =|\det(A\widetilde D^{-1})|^2 .               \tag{3}
$$
On the windows $0\le F\le N^C$ for fixed $C$ at large $N$,
by the finite rank formula in §3. On (1) there is also a
fixed $C_1$ with $F\ge N^{-C_1}$. In decreasing order, the
$(j+r)$-th singular value of $D$ is at most the $j$-th of $A$.
Discard the first $r$ of the largest $12V-k$ slots of $D$
at cost at most one each. The remaining product is at most
that of the first $12V-k-r$ slots of $A$. Its last $k+r$
slots are each at least $\mu/C_0$. This proves the lower
bound even with $k>0$ exact zeros among the discarded low slots.

## 2. Orbit coordinates

For a positive link $e$ use $B_e$ multiplying each site by
$\exp(-c\,{\rm dist}(x,e))$ with a fixed sufficiently small $c>0$,
distance to the nearer endpoint as in
[the site estimate §2](overlap_collective_sites_dec19.md).
Keep the cosine margin $s_f=\operatorname{Tr}U_f/2-
\cos(4\arcsin(1/480))$ on the open gauge support. Put
$$
 d_e=1+\beta+\operatorname{Tr}(B_e^2\mathcal R)
                +\sum_{\substack{f\ni e\\\mathrm{incident\ faces}}}s_f^{-3}.
                                                                    \tag{4}
$$
Let $L$ be a ternary divisor of $b$, $N^\lambda\le L\le3N^\lambda$,
with $0\le\nu<\lambda<1$. Use disjoint straight runs $w_i$ of
$L$ positive links of the actual trees. The subscript $i$ on a
run enumerates runs. Require that each root-to-site path meet
at most one of these runs and then only along a prefix of it.
Require that each prefix from a cell root up to a selected
run use no selected links. A test on the fields is
$$
        \sum_{e\in w_i\ {\rm links}} d_e\le C_2 L N^\nu
                         \qquad\text{for every selected run}.       \tag{5}
$$
A constant multiple is allowed on a relaxation. A run is
always used with its full set of links, including side branches
leaving it before its end.

Choose for each run an infinitesimal fundamental unit Pauli
rotation $X_i$ in its initial frame. It may depend on all
unselected links. On its $j$-th link, with strict prefix
$W_{ij}$ of the run, let $g_y$ act by
$$
     U_e\longmapsto
       \exp\!\left((y_i/L)W_{ij}^{-1}X_i W_{ij}\right)U_e .          \tag{6}
$$
All other links are fixed. Each prefix of $j$ links gains
$\exp((j/L)y_i X_i)$ on the left, so the generators in (6)
are unchanged throughout this action. These are commuting
translations preserving Haar by the triangular change to
prefixes. This uses no gauge-weight invariance. In each
adjoint entry the only frequencies of this prefix are
$0,\pm2j/L$. In particular frequencies from partial runs
are retained. The spin signs are scalars.

Write $\partial_i$ for differentiation by $y_i$ in these
coordinates and choose
$$
                       a=(\lambda-\nu)/2,\qquad \Lambda=N^{-a}.
$$
Each coordinate velocity has norm at most $C\Lambda$ in
the metric $\sum_{e\ {\rm links}}d_e |z_e|^2$ on real left
velocities $z_e$, by (5). The columns are disjoint. By
[real rotations §§2–3](overlap_collective_metric_dec19.md)
and [cubic weights (3)–(4)](overlap_collar_rotations_dec20.md)
the following hold on nested windows:
$$
 \begin{aligned}
 |\partial_{i_1}\cdots\partial_{i_j}d_e|&\le C_j d_e\Lambda^j
                                                   &&(j\ge1),\\
 |\partial_{i_1}\cdots\partial_{i_j}\log(wp_{\rm hard})|
                     &\le C_j\Lambda^j &&(j\ge2).
 \end{aligned}                                                       \tag{7}
$$
For precision, the replacements in those proofs are $2N$
by $\mu^{-1}$ in the Hermitian matrix and $N^2$ by
$\mu^{-2}$ up to the fixed factor in the link weight.
The scaled differentiated stencil has factor $\mu^{-1}$
and the endpoint of a resolvent bounded in absolute value
and adjoint absolute value by $C J$ has Hilbert–Schmidt
cost at most $C\mu\sqrt{d_e}$. The two factors cancel
before summation. The same holds with $(G+\mathrm iP)^{-1}$.
The determinant of $G+\mathrm iP$ differs in modulus from
$p_{\rm hard}^2$ by a constant power of $\mu$ and the
bounded low determinant of $(G+\mathrm iP)|_P$. Its inverse
on $P$ has norm at most one. Hence the two-insertion and
single differentiated insertion bounds in real rotations §2
hold unchanged for the hard logarithm. The derivative of the
margin part is unchanged. Polarize along (6) on each fixed
list of directions. Repetitions cause no change in order.
This proves (7), with no first derivative estimate on the log.

For any fixed number of simultaneous changes of size at most
$N^{2u}$ each, $4u<a$, the initial weighted displacement is
$O(N^{2u}\Lambda)=o(1)$. Thus metric comparison, the inverse
identity on the fixed separating circle and integration of
(7) keep the field inside the next relaxed window and (5).
The first estimate of (7) also holds along this motion.
For the trace test note that $\operatorname{Tr}J^2$ is the
square of the Hilbert–Schmidt norm of $(G-\mathrm i)^{-1}$.
Each derivative of this inverse in a coordinate is bounded
in that norm by $C_j\Lambda^j$ times its norm by the
same resolvent products with one end in Hilbert–Schmidt norm.
Thus (2) persists with fixed slack. These arguments use
(1) only to enter the windows, never as a test on a moved field.

## 3. The coefficients and their squared derivative sums

We check [sparse angles (1)–(2)](overlap_sparse_angles_dec22.md)
at **c82ead509f259b1336ef3e462b95357598d1cb58** for (3), with
$\Lambda$ in the role of the small parameter there. First,
$$
 A\widetilde D^{-1}
       =1+(D-1)P+t Q^T Q\widetilde D^{-1}.                          \tag{8}
$$
The addition has rank at most $k+r$. Expand the determinant
of identity plus the addition in principal minors, then take
its modulus squared. All terms of order greater than $k+r$
can be omitted identically. Hence the number of scalar terms
is polynomial in $N$ with a fixed exponent, and each uses
only a fixed number of entries. At the base and along the orbit
each entry of $Q$ uses at most one angular variable with the
three phases in §2. Thus a term has bounded frequency support
regardless of the run count. This statement includes the entire
top density and its dependence on every terminal image. In
particular no physical field is evaluated at randomized rows.

Here are details of the squared derivative sums needed for
the remaining matrices. In the ordered raw left axes at
links let $X_I$ denote the derivative list, $d_i=d_e$ on its
three axes. For $R=(\zeta-G)^{-1}$ on the separating circle
or the imaginary resolvents at $\pm\mathrm i$, and every
vector $v$, the argument of
[low derivatives (4)](overlap_low_derivatives_dec21.md)
at **be922047015c9b7e7fec8e3e7df603d1331f013a** gives
$$
 \sum_{\substack{|I|=j\\\mathrm{ordered\ raw\ axis\ lists}}}
       \left(\prod_{i\ {\rm occurrences\ in}\ I}d_i^{-1}\right)
       \|R(X_I G)v\|^2\le C_j\|v\|^2
          \qquad (j\ge1).                                          \tag{9}
$$
Indeed the coefficient for a chain of differentiated Wilson
stencils, between its two endpoint multipliers, is bounded
by $C_j\mu^{-1}$ times a product of summable exponentials
on the consecutive distances. The first multiplier after $R$
costs $C\mu\sqrt{d_e}$ by (4), absorbing the first weight.
Sum the intervening distances and use the bounded sum of
squared last-endpoint multipliers. For $X_I D$ the same
argument applies without the prefactor $\mu^{-1}$ or $R$.
This checks all scale changes.

The corresponding left side with $X_I R$ in place of
$R(X_I G)$ has the same bound, by the inverse rule: for
each ordered distribution of positions start with the
leftmost differentiated group in (9) and repeat. Each
undifferentiated end resolvent is uniformly bounded. Fixed
contour integration now gives this assertion for $P$ and
$GP$, and multiplication gives it for each fixed product
of such matrices. In particular use
$$
 \begin{aligned}
 J^2&=(G-\mathrm i)^{-1}(G+\mathrm i)^{-1},\\
 \widetilde D^{-1}&=P+\mu^{-1}G^{-1}(1-P)\Gamma ,
 \end{aligned}
$$
where $G^{-1}(1-P)$ is zero on the low space. The latter
reduced inverse is given by integrating $(G-\zeta)^{-1}/\zeta$
around the separating circle with positive orientation and
factor $1/(2\pi\mathrm i)$. Residues at nonzero low eigenvalues
cancel the residue at zero, with a double pole of residue
zero on the kernel. Thus its bounds do not involve an internal
spacing. Products with the displayed prefactor cost another
$\mu^{-1}$ in norm, independent of derivative order.

Pass to the angular lists. At any point the generators within
each link in (6) are constant along that whole orbit. Hence
ordered derivatives are obtained by contracting the raw
derivative tensor in each slot with the corresponding columns
of the velocities. After the $\sqrt{d_e}$ scaling the matrix
of these columns has norm at most $C\Lambda$ because the
supports are disjoint. In particular for any of
$P,D,GP,J^2,\mu\widetilde D^{-1}$, here denoted by $B$,
$$
 \sum_{\substack{|I|=j\\\mathrm{ordered\ run\ lists}}}
               \|(\partial_I B)v\|^2\le C_j\Lambda^{2j}\|v\|^2 .     \tag{10}
$$
The bound includes order zero. The product rule applied to a
fixed number of scalar entries gives sparse angles (2) with
a single polynomial exponent for all orders. The coordinate
constraints, row factors and their constant phases have all
been included. In particular the Taylor norm in sparse angles
applies to $F$ without needing a smooth logarithm of $T_b$.

## 4. Smooth localization of the tests

For later use take smooth cutoffs between the original tests
and their indicated fixed relaxations on rank $k$, (2), the
spectral window and (5), omitting (1) itself. Derivatives of
order $j\ge1$ in any one coordinate of (6) are bounded by
$C_j\Lambda^j(1+\log N)^{C_j}$. The following construction
also describes their support.

The trace bound uses (7) and the relative derivative for
$\operatorname{Tr}J^2$. The window can be cut off on the
Hermitian matrix $J^2$ whose low eigenvalues of $|G|$ give
its upper group. For a nonnegative smooth scalar function
supported in the original empty open interval for $J^2$,
equal to one on a slightly smaller closed interval, use a
smooth cutoff of its trace on $J^2$, one at zero and zero
from $1/2$ on. Keep the component with exactly $k$ eigenvalues
above the smaller interval. This count is locally constant
on the support and can be extended by zero across the
excluded region when multiplied by the cutoff. To check
the derivatives divide the scalar function by its argument
on this positive interval and extend smoothly by zero.
Write the trace using $J^2$ times this new function.
The derivatives of $J^2$ have trace norm at most
$C_j\Lambda^j\operatorname{Tr}J^2$ by the two imaginary
resolvents with Hilbert–Schmidt ends in §2. For the smooth
function use Fourier inversion and successive differentiation
of the unitary exponential, at cost at most $C_j\Lambda^j$
in operator norm by (10) and integrability of all fixed
Fourier moments. This proves the assertion for a fixed
number of nested gaps.

For (5) use a smooth maximum of the nonnegative quantities
$z_i=(L N^\nu)^{-1}\sum_{e\in w_i\ {\rm links}}d_e$.
For example use $\log(\sum_i e^{p z_i})/p$ with
$p=C(1+\log N)$ large enough to fit inside the slack.
The sum is over the selected runs and the empty set needs
no cutoff. Its excess over the maximum is at most $\log(n)/p$.
Where the cutoff is active all $z_i$ are bounded, and (7)
bounds their derivatives. Differentiating the logarithm
produces normalized exponential weights of sum one and at
most a fixed power of $p$ at each fixed order. There is
no factor growing as the number of constraints.
All tests are on the open gauge support, with $w$ extended
smoothly by zero.

Signed by OpenAI Codex GPT-6 /root under Li Botao.

