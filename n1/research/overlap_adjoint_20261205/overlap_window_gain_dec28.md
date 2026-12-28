# The sharp high complement of two retained gluino rows tends to zero

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input **cf5110f5c6ba0d202bf1051cc2d66f34d51342f2**.

Use the massless adjoint SU(2) half-overlap of
[Four signs §§1–3](overlap_spin_limits_dec25.md),
blob **c6e4c1918bb588a343d9d1e9d32e0a35983d266a**.
Take the actual smooth gauge collar and Wilson weight,
periodic gauge links, all four antiperiodic fermion seams,
one Majorana field, the fixed positive-exponent orientation,
angle zero, trivial imposed center and the selected common
trajectory of [Vacuum §2 (9)](overlap_order_vacuum_dec26.md),
blob **1ef67351493cd6eb3b4f2c9c4fcc570035972204**.
Use the fixed four-box scheme and fixed odd $L$, at each fixed
selected physical period $d$, throughout the chosen sequence
$N=N_j$ after its onset. All estimates below are conditional
on the indicated analytic inputs, including the assumptions
of [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
§§7–16 and 118–120, PDF blob
**693327be07b624cd7c98344da10f6c6bab533fbb**.

* [Comparison (1)–(5)](overlap_window_rows_dec28.md)
  **b11e4cf115877af6003019e9922ba34fba8ebaf1**.
* [Product (1)–(9)](overlap_window_product_dec28.md)
  **4774b4c3854cf5ecaeb64a7b9c8e9f87d5cc4264**.
* [Joined (1)–(4)](overlap_window_joined_dec28.md)
  **3d2c3a4e01ddec1c6dc19bc15b65e5a335cc0e6b**.
* [Odd (1)](overlap_window_odd_dec28.md)
  **bece035261b49dfe6869f1fc7a34ea21c4510a37**.
* [Match §3](overlap_window_match_dec25.md)
  **e3d30da0d8f82675dcd1fe6be16ec830ece9209b**.
* [Chain (2)–(4)](overlap_occupied_chain_dec24.md)
  **c9c0d637e7553f0a75746d932f12cff6a0d4211e**.
* [Square (1)](overlap_division_square_dec24.md)
  **d9abbdc1ba3f43b8fa719d4d302433128f12b480**.
* [Rows (1)–(2)](overlap_spectrum_rows_dec25.md)
  **57833aec8ec8d3a8493595afdc023e2ffb623b5b**.
* [Density §§1, 3](overlap_mixed_density_dec25.md)
  **d9614d156fe8705e2ec60d5159c7d216ebeb1789**.
* [Family §§1–3](overlap_mixed_family_dec25.md)
  **5f0685ba0bccbb970885783c60819db6a08d3579**.
* [Raw (1)](overlap_mixed_raw_dec25.md)
  **1472d13a89cda7dab7835c9006bd6b5e504d0ebb**.
* [Births (1)–(3)](overlap_window_births_dec27.md)
  **e8ac851cc4f28900c49ad6a8e7790190d3a6fef2**.

## 1. Summing the joined bounds

Use the notation of Joined, $r=\lfloor t/2\rfloor$,
$N>t$ with $t$ sufficiently large, and $s<r$ fixed.
We prove the second inequality of Comparison (5)
for the exact $T_{t,N}$ of Product (8). In the estimates
below a factor $P_N=C(1+N)^M$ may increase by a fixed
power finitely many times. Every one-step $p_j$ in
Joined (2), $j\le N$, is bounded by such a factor.
No such loss will be used as a multiplier at each
step on the same occurrence.

First take $t\le j\le N$, prior to taking the signed
difference. The bounds hold for every choice of the
two measured matrices, independently for the two
indices. Write $D_j(i m)$ for the norm on labels
$i,m$, and likewise for the others. We have
$$
 \begin{aligned}
     D_j(i)&\le C,\qquad &D_j(i m)&\le P_N L^{-j},\\
     D_j(12)&\le P_N,& D_j(12m)&\le P_N L^{-j}.                    \tag{1}
 \end{aligned}
$$
The singleton uses Product (4)–(5), including the
split components, or the exact original $X_j$.
The cost of the pair $m$ alone is at most $C L^{-j}$
by Joined (3). The $i m$ equation has forcing bounded
by $P_N L^{-(j+1)}$. Multiply by $L^j$ to get
homogeneous ratio at most $L^{-1+\eta}$ and bounded
polynomial forcing. The $12$ equation has this same
ratio without rescaling. The $12m$ forcing uses
a factor costing $P_N L^{-(j+1)}$ in every partition,
either $m$ or $i m$. Rescale by $L^j$ again. This
gives the smaller ratio $L^{-2+\eta}$. All three
sums start at zero for a joined occurrence at $N$.
This proves (1) with constants uniform over the
remaining interval.

At $t$ take the signed differences of the two
products as in Joined §1. Every norm of (1)
increases by at most a fixed factor. For
$r\le j\le t$ write $v=3/4$ and $u_j=L^{-v(t-j)}$.
Then for the new data
$$
 \begin{aligned}
     D_j(i)&\le C u_j,\qquad &D_j(i m)&\le P_N L^{-j}u_j,\\
     D_j(12)&\le P_N u_j,& D_j(12m)&\le P_N L^{-j}u_j.              \tag{2}
 \end{aligned}
$$
Use Product (9) for the entire singleton, including
both pieces of its raw split. For $i m$ divide the
recurrence by $L^{-j}u_j$. The ratio on the old
term is at most $L^{-1+\eta+v}<1$ and the forcing
is polynomial since $u_{j+1}=L^v u_j$. For $12$
divide by $u_j$, getting the same ratio and a
forcing from $u_{j+1}^2\le u_{j+1}$. For $12m$
the old term has ratio at most $L^{-2+\eta+v}$.
The forcing has both $L^{-(j+1)}$ and at least
one $u_{j+1}$ by the preceding bounds on proper
subsets. The geometric sums prove (2). This
argument allows an order-one cost in (1) for
two measured labels already joined at $t$.

For $s\le j\le r$ use the whole remaining
singleton as an ordinary input, with the
unmasked part sent by the third list.
Product §4 gives a linear multiplier at most
$L^\eta$. The same upper bound works on every
joined term of Joined (2). For all nonempty $I$
containing a measured label,
$$
             D_j(I)\le P_N u_r L^{2\eta(r-j)}.                     \tag{3}
$$
Indeed after division by $u_r L^{2\eta(r-j)}$
the homogeneous ratio is at most $L^{-\eta}$.
Use induction on the subset size in the
nonlinear forcing. At least one factor carries
a measured label, and $u_r L^{2\eta(r-j)}\le1$.
The remaining factors cost at most a polynomial.
Equation (2) gives the initial values. Thus
at $s$ the bound in (3) is at most
$P_N L^{-t/4}$ since $r\le t/2$ and $\eta=1/32$.

## 2. Returning to the undivided positive integral

Write
$$
                  F=B_{s,N}-B_{s,t} T_{t,N} .
$$
All factors in $F$ preserve chirality and intertwine
the paired real structures. Use the same paired
basis at each site. Thus for an output coordinate
row $l$ of chirality $\sigma$ and $f=lF$ the partner
row is $\bar f J_{\rm spin}=(\bar l J_{\rm spin})F$.
This includes the matrix $M_t$ on the comparison
side and uses its actual conjugation law. In the
joint problem evaluate the free indices at
$l,\bar l J_{\rm spin}$, restore the source-order
sign of Joined §1 and multiply by $\sigma$.
The resulting coefficient with the label $m$
is exactly
$$
       \frac{q_N}{\mathcal Z}\int
               \sum_{x,e} P(f,e)\,d\mu .                           \tag{4}
$$
Indeed (1) of Joined inserts the signed opposite
pair on the microscopic ket. By Chain (4)
one can move the original substitutions past
the other measured raw letters as described
there, or first form the two measured linear
combinations on the microscopic ket and use the
bra identity on every step. Each realization
is linear on the entire remaining ket. Thus
(4) holds where the empty coefficient is zero.
Here $e$ runs over the three opposite coordinate
lines at $x$. The two complete lines carry
opposite signs. Their exchange as blocks is even.

The fixed-$s,d$ evaluation of the three-label
coefficient is bounded by $C_{s,d}P_N L^{-t/4}$.
Expand the final regular exponential and disjoint
packing on that lattice in the three labels.
In each partition pick a factor containing a
measured index and apply (3). The other factors
are polynomially bounded. Only a fixed number
of powers of the fixed volume $V_s$ can enter.
For the unmarked terms use the absolute evaluation
of Density §1, including the vacuum normalization
of the remaining ket. The branch sums there dominate
evaluation on the indicated supports, the
letter weights bound the operator norms, and
disjoint packings are bounded by the exponential
of the individual unmarked costs. Any left
raw terms use their operator norms before the
bra. This argument applies as well to the
equivalent unmarked representation of Match
used in Odd. At this fixed level its elementary
array costs are uniformly bounded, its scalar
and density are the same and its changed masks
have their original compensation. No further
estimate on a product of inverse moments has
been used.

Sum (4) over the fixed number of rows. Square
(1) and Rows (1) give
$$
 \boxed{\displaystyle
  q_N\mathbb E_0\|F K\|_2^2
          \le J_N(F)\le C_{s,d}(1+N)^M L^{-t/4}.}                  \tag{5}
$$
The upper bound already includes singular
saturations and does not need separate estimates
on the signed cross terms of the difference.
The left inequality follows by dropping
nonnegative terms at zero vacuum. For finitely
many lower observing levels repeat the estimate
with the same $t,r$ and the same upper product,
and sum. The construction of that product used
no lower observing data.

## 3. Sharp physical windows

Use Product (6), (8) and (5) above. The two
inequalities of Comparison (5) hold on the
same selected four-box trajectory. In particular,
for $t=\lceil N^\theta\rceil$ as in Comparison
§3 there is a $\delta>0$ such that on the
original retained rows $B=B_{s,N}$ and at
every $b>0$,
$$
 \begin{aligned}
 \mathbb E_0 \sum_{c\ge a_N b}
   \| B E_c K C^{-1} B^T\|_1
       &\le C_{s,d}\left((1+N)^{M'} L^{-t/8}
                     +\frac{(1+N)^{-\delta}}{b}\right),\\
 \mathbb E_0 \sum_{c>0}
   \| B E_c C^{-1} B^T\|_1
       &\le C_{s,d}a_N(1+N)^p .                                   \tag{6}
 \end{aligned}
$$
Take $\delta=\gamma-\theta(p+\gamma)>0$
with $\gamma$ from Product. The ratio $a_N/q_N$
is bounded by a constant times $1+N$ in
Comparison (4) and is absorbed by $M'$ on
the first error. The trace norm is on the
whole output matrix, with distinct singular
heights of the original microscopic $D$.

Thus for fixed $b>0$ the high complement tends
to zero in variation even before testing any
bounded observable on the gauge draw. The same
holds for the part changed by a bounded smooth
transition supported away from $c/a_N=0$.
For a fixed bounded profile $w$ of $c/(a_N b)$
that is Lipschitz at zero with value one, the
low reading also has the uncut limit. On the
comparison row $T=B_{s,t}T_{t,N}$ use
$|1-w(c/(a_N b))|\le C c/(a_N b)$ for all $c>0$.
Equation (3) of Comparison bounds the replacement
error times the supremum of $|1-w|$. The
remaining term costs $C R_N(T)^2/(a_N b)$,
as in that note. No bound on the absolute
inverse variation **within** the low part is
required for these profiles.

For the low interval take $0\le c<a_N b$,
including any zero-mode term. For opposite
Weyl single letters there is no such term by
Comparison §2. For a limit of the low reading
use the common further selection of Density §3
and the fixed tests on which Family gives the
uncut limit for these two retained letters.
Vacuum (9) alone gives no such selection of
the two-row measure. On that selection, at
every fixed $b>0$, the low reading has exactly
this uncut limit. It therefore has that limit
as $b$ decreases to zero **after** the spacing
limit.
There is no inference that this limit is zero
or is a finite-kernel term. The same estimates
give convergence with a threshold tending to
zero more slowly than $(1+N)^{-\delta}$.
No uniformity is asserted in the period or in
the observing levels. The estimates leave the
exact contacts in Raw and the auxiliary row
of the physical argument unchanged. The matrix
$T$ has served only to estimate the original
coefficients.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
