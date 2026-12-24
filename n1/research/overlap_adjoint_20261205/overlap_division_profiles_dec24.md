# Summing the true path profiles on equal thermal sides

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C14.2, C17 and C18.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Input [passage (1)–(4)](overlap_division_passage_dec24.md)
through **f622e5e97fe41db55cd5c45027c84bd679559692**,
[sites (7)–(8)](overlap_division_sites_dec24.md) and
[square (1)–(3)](overlap_division_square_dec24.md).
Here we control variation in **all the gauge links**
of the original centered coefficients. In particular
there is no need to charge a conditional inverse to
a field with vanishing Pfaffian.

## 1. Periods, cutoff and rows

Keep the real target, microscopic spacing $a=a_N$,
period $d=3^i$ in physical units and side $n=d/a$
in lattice units. The reference side $n_0$ and
$L$ stay fixed. Work on the common sequence
of [target (2)](overlap_division_target_dec24.md),
using its period-dependent onsets, including
the onset in sites §4. Choose $C_0$ large enough
for the volume constants of sites, bonds and
passage. With $\varepsilon=10^{-9}$ as in sites,
increase the onset at each period to require
$$
      e^{C_0 V_0}(1+d)^4 (1+y_N)^{10}\le a^{-\varepsilon},
          \qquad y_N=x+N\ell,\qquad V_0=(n_0d)^4 .                 \tag{1}
$$
This is possible at **every fixed** period since
$a^{-1}=n_0 L^N$. At periods outside the selected
volume sequence one uses the corresponding fixed
deficit in $C_0$. One can include the first $r$
periods simultaneously at the $r$th diagonal
choice by taking the maximum of their finitely
many onsets. All final bounds below are independent
of period on this range. This describes both
continuum first and expanding equal-sided sequences.
There is no claim of an infinite-volume estimate
at one fixed microscopic cutoff.

Take every ternary width $h=3^k$ through $n/32$.
At each width use the fixed disjoint cells of
the corresponding blocking partition. The
weights $w_{h,X}$ below are deterministic.
On a cell of width $h$ at root $X$ take a
deterministic complex spin-color profile $f_{h,X}(v)$
of site norm at most one, and the signed adjoint
transport $R_{h,X}(v)$ back to $X$. Use the original
descending path, or any fixed coordinate-monotone
unit-edge path in the cell from $X$ to the site,
read backwards. Choices can be different for
each site and tag. This includes the four- and
six-run probes in [means §1](overlap_folded_means_dec24.md),
blob **9a9724ceb3d332ff86eafeb3b1bb0f3c03dca5db**.
For the other probes this describes fine means
only. The actual retained noisy fields use their
prescribed kernels throughout. For a tag take
the sum of rows, written here as a column before
transposition,
$$
   v=\sum_{\substack{h,X\\\mathrm{widths,\ roots}}}
             w_{h,X} h^{-2}\mathbf1_{\rm cell}
                            R_{h,X}^T f_{h,X},\qquad
         \sum_{\substack{h,X\\\mathrm{widths,\ roots}}}
                                  |w_{h,X}|^2\le1 .                 \tag{2}
$$
Take one path rule per width and cell in each
such tag. The same argument permits a bounded
number of superposed rules with the corresponding
constant. The unit ball includes both
[joint kernel §1](overlap_joint_kernel_dec24.md)
and [roots §1](overlap_joint_roots_dec24.md).
For these tags use centered letters with the
ordinary fine row $a^{1/2}v^T$.

For $m\ge1$ slots of this kind let $T_m$ denote
the original undivided centered source coefficient,
with all the transports in (2) inside the integral.
The following bound holds for arbitrary lists:
$$
     \boxed{\displaystyle
       \frac1{\mathcal Z}\int |T_m|\,d\mu
             \le \big[C a^{\varepsilon}
                              (1+m)^{9/10}\big]^m .}               \tag{3}
$$
All constants use only the fixed choices above.
This bound includes any gauge spectator of
modulus at most one. We prove a stronger power
at small degrees by estimating the **signed**
gauge integral on auxiliary lists of physical
rows before applying the square identity. At
large degrees it is important to change the
summation estimate.

## 2. The signed integral on short lists

Assume $1\le m\le a^{-1/10^6}$. We claim
$$
        \frac{\left|\int T_m\,d\mu\right|}{\mathcal Z}
                                 \le (C a^{1/500})^m .             \tag{4}
$$
This statement alone has no gauge spectator.
First choose a width and root per letter
in the multilinear expansion. If any root
occurs just once, the contribution is zero.
Indeed a fine gauge rotation at the root
cancels at all internal points of every path.
At each word site it cancels against the
transformation of the full coordinate ket,
leaving just the rotations on the data at
their roots. The integral of one adjoint
matrix over Haar is zero. The argument uses
the entire spin-color contraction before
taking individual components, also when a
root is an endpoint or lies on another path.

For any fixed widths the sum of products
of absolute weights over the remaining
roots is at most $m^m$. Partition the
positions into classes of equal root. For
one class of size $s\ge2$, Hölder with
all exponents $s$ gives a cost at most
one by (2) and the counting norm inequality.
Drop distinctness between classes and
bound the number of partitions by $m^m$.
The number of possible widths is at most
$C(1+d)(1+y_N)$ since $n=d n_0 L^N$.

Fix the widths and the roots. Expand into
coordinates at cost $C^m$ and take the site
sums as expectations over independent points
$z_j$ uniform in their prescribed cells.
The prefactor for letter $j$ is $a^{1/2}h_j^2$.
These point distributions do not change the
gauge measure. Use $D_*=\lceil a^{-1/20}\rceil$
as in passage. If some letter has width
at least $a^{-1/8}$, its path has length
at least $10D_*$, and the word site is
farther than $10D_*$ from **every other path**
including the other word sites, apply the
last argument of passage §3 to that letter.
The stretch from $D_*$ to $2D_*$ steps back
is available and is traversed just once.
Monotonicity gives the distance and
nonintersection assertions there for any
of the paths in (2). Thus passage (4)
applies without a digit-grid restriction
in this case. Including the site prefactors
costs at most
$$
               e^{C_0V_0}(C d^2 a^{8-3/2})^m .                    \tag{5}
$$

For all configurations of points put
$$
 d_j=\min\left(L^N,\ 1+\min_{i\ne j}d(z_j,z_i)\right),
                \qquad p=\theta/2=3/2-\varepsilon ,
$$
with $d(\cdot,\cdot)$ the periodic maximum
distance and a lone point using the cap.
Sites (7)–(8) with no added groups bounds
the original word in **absolute** gauge
integral, divided by $\mathcal Z$, by
$$
        e^{C_0 V_0}
        \big[C(1+m)^{13/100} y_N^{\varepsilon/2}
                         b_N^p\big]^m
                  \prod_{\substack{j\\\mathrm{letters}}}d_j^{-p}. \tag{6}
$$
It suffices to bound each transport entry
by one here. For $s=6/5$,
$$
  \left(\mathbb E\prod_{\substack{j\\\mathrm{letters}}}
                      d_j^{-ps}\right)^{1/s}
       \le [C(1+m)(1+d)^p]^m
             \prod_{\substack{j\\\mathrm{letters}}}h_j^{-p}.       \tag{7}
$$
For detail, bound each factor by the
cap term $L^{-Nps}$ plus the sum of
$(1+d(z_j,z_i))^{-ps}$ over $i\ne j$.
The cap is at most $(n_0 d)^{ps}h_j^{-ps}$.
A chosen edge points from $j$ to $i$.
For the uniform point at $j$, with any fixed
target, the average of $(1+d(z_j,z_i))^{-v}$
is at most $C_v h_j^{-v}$ for $0<v<4$:
sum shells to $h_j$ and bound the rest
by $h_j^{-v}$. Integrate vertices with
no incoming edge first. All that can remain
are directed cycles of length at least two.
For a cycle use the trace of the product of
the edge kernels between the respective
probability spaces. Its absolute value is
at most the product of the Hilbert–Schmidt
norms, by two-factor Cauchy–Schwarz and
operator norm bounded by Hilbert–Schmidt
norm on the remaining factors. Each such
norm costs $C h_j^{-ps}$ by the same shell
sum at $2ps<4$. There are at most $m^m$
choices, proving (7).
It remains to restrict (7) to configurations
with no qualifying passage in the preceding
test. Call a width large if $h_j\ge a^{-1/8}$.
For a large vertex record either a short path
to its own root or one other path within
$10D_*$ of its point. For any fixed choice of
target point and path at another vertex the
conditional probability of the latter event
is at most
$$
                 C(D_*/h_j)^3\le C' a^{9/40}.
$$
In fact the part of the other path in the
enlarged cell of $j$ has length at most
$C h_j$ on a lift because it is coordinate
monotone. The intersection on that lift
is a single interval of the path. Only a
bounded number of lifts can meet it since
the widths are at most $n/32$. Cover the
interval by $C(1+h_j/D_*)$ balls of radius
$2D_*$ and enlarge each by $10D_*$.
This bounds the volume by $C h_j D_*^3$.
The short path event costs at most
$C(D_*/h_j)^4$ directly by its root.
Use one edge per prescribed other path,
with a root test as a terminal condition.
Delete one edge in every directed cycle,
then integrate the vertices with no incoming
edges successively. At least half of the
large vertices still have a charged test.
If at least $m/2$ vertices are large, the
union over the records has probability at most
$$
                       [C(1+m)]^m a^{9m/160}.
$$
Hölder with (7) recovers its power $1/6$.
If fewer than $m/2$ vertices are large,
use (7) without any restriction. In this
case the smaller widths instead give at
least $m/2$ factors
$$
        a^{1/2} h_j^{2-p}
             \le a^{1/2-(2-p)/8}\le a^{2/5}.
$$
For every other width the same factor is
at most $(1+d)a^{-\varepsilon}$.
This includes widths larger than the unit
physical side.

Combining (5)–(7), summing roots and
widths and increasing a fixed constant, the
bound on the left of (4) is at most
$$
 e^{C_0V_0}\!
 \left[C(1+m)^4(1+y_N)^6(1+d)^4
                       a^{9/960-\varepsilon}\right]^m .            \tag{8}
$$
For the power of $1+d$ in this display use
$(1+d)^p$ in (7), $(1+d)^{2-p}$ for the
site factor, and one further power for the
number of widths. The coarser estimate by
$(1+d)$ for the site factor also suffices.
The factor $b_N^p$ and the count of widths
fit inside the displayed coupling power.
By (1) and $m\le a^{-1/10^6}$ the remaining
exponent is at least
$9/960-2\varepsilon-4/10^6>1/500$.
This proves (4).

## 3. Returning to variations

For $m\le a^{-1/10^6}/2$ first take chiral
rows in (2) and append their partners
as in square §1. All these rows obey (2),
since color transports are real and spin
blind. For a subset $A$ of the $m$ labels,
the integral of the complete-line coefficient
$P(A)$ is nonnegative and (4) applied to
its $2|A|$ slots gives
$$
          \frac1{\mathcal Z}\int P(A)\,d\mu
                           \le (C a^{1/500})^{2|A|}.
$$
Include the empty set by equality. Apply
square (3) to obtain
$$
           \frac1{\mathcal Z}\int |T_m|\,d\mu
                         \le (2 C a^{1/500})^m .                   \tag{9}
$$
This step uses the **same** gauge field in
all slots before integration. The original
gauge spectator, if present, is bounded
after this application. Splitting general
rows into their two chiralities costs another
factor at most $2^m$. The argument works on
null strata because it only pairs undivided
centered coefficients.

## 4. Arbitrarily large orders

Now retain just the absolute point bound (6).
For the $j$th tag write $f_j(z)$ for its
nonnegative site envelope obtained by replacing
the weights in (2) by their moduli, the transports
by one and the profile by its site norm.
The counting norm satisfies
$$
             \|f_j\|_2\le [C(1+d)(1+y_N)]^{1/2}.
$$
At one width use the disjoint cells and
$h^{-4}$ times their site count. Then use
Cauchy–Schwarz in the width index. Color
and spin expansion costs just $C^m$.
There is a useful bound on the resulting
**unnormalized counting** sum:
$$
  \sum_{\substack{z_1,\ldots,z_m\\\mathrm{fine\ sites}}}
       \prod_{\substack{1\le j\le m\\\mathrm{letters}}}
                    f_j(z_j)d_j^{-p}
    \le [C (1+d)^p n^{2-p} (1+m)^{p/2}]^m
            \prod_{\substack{1\le j\le m\\\mathrm{letters}}}
                                            \|f_j\|_2 .             \tag{10}
$$
To prove it take $H=n/\sqrt m$. If $H<1$,
use $d_j^{-p}\le1$ and
$\|f_j\|_1\le n^2\|f_j\|_2$.
Otherwise split each weight into the upper
bound $\max(H^{-p},L^{-Np})$ plus the sum
over other points within $H$ of the kernel
$(1+d(z_j,z_i))^{-p}$. A terminal vertex
costs at most $C(1+d)^p n^2 H^{-p}\|f_j\|_2$.
On integrating a leaf with an edge to $i$
use Cauchy–Schwarz in the site of $j$,
at cost $C H^{2-p}\|f_j\|_2$ since $2p<4$.
On a cycle put $f_j$ on the source of
its own edge. Its kernel on the counting
spaces has Hilbert–Schmidt norm at most
$C H^{2-p}\|f_j\|_2$. The trace bound of
(7) applies again. Summing all choices
therefore costs per vertex, apart from the
counting norm,
$$
       C(1+d)^p n^2 H^{-p}+C m H^{2-p}
                       \le C'(1+d)^p n^{2-p}m^{p/2}.
$$
This proves (10) including all coincidences,
with no factorial estimate on partitions.

Include $a^{m/2}$ and use
$a^{1/2}n^{2-p}=d^{2-p}a^{-\varepsilon}$.
By (6) and (10) the left side of (3) is
bounded by
$$
      e^{C_0V_0}
       \left[C(1+d)^4(1+y_N)^6
                 (1+m)^{13/100+p/2}a^{-\varepsilon}\right]^m
       \le \left[C(1+m)^{88/100} a^{-2\varepsilon}\right]^m .       \tag{11}
$$
At $m>a^{-1/10^6}/2$, $(1+m)^{2/100}$
is at least $2^{-2/100}a^{-2/10^8}$.
Since $2/10^8>3\varepsilon$, (11) gives
(3) on this whole range. Together with
(9) it proves the claim.

The estimate treats the **summed** original
centered coefficient. It makes no assertion
about absolute variation in additional
singular-value labels after resolving a word
into spectral parts. The next issue is to
restore contacts, mixed equations and all
the actual noise births without changing
the microscopic gauge variation.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
