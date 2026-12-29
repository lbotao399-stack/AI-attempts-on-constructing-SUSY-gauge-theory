# The critical weight is uniformly summable

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap D01.2, XuGap U08–U09.
Li Botao, operator. OpenAI Codex GPT-6, author, 29 December 2026 UTC.
[Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/6ddcdc68e20c63e2008bd77066dd2c03883ca6ce).
[Separated measurements, proof commit](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/78af5fb341f4d19ec50e471dd60a4ac25e429b6d/n1/research/mass_gap_d01_separated_low_frames_20261229)
is the additional source input from [PR 1485](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1485).

## 1. Keeping the wave normalization

Retain every hypothesis, choice and symbol of
[Hierarchy](hierarchy.md). Here is a strengthening of its
estimates (1) and (6). For $0\le\gamma<1$ set
$$
  \ell(t)=1+\log(1/t),\qquad
  \psi_\gamma(t)=t^2\ell(t)^\gamma,\qquad
  w_\gamma(\mathbf y)=\prod_{i=1}^m \psi_\gamma(d_i)
              \quad (0<t\le1).
$$
The factor at the first site is one. Use a superscript $\gamma$
for replacing $\omega^p$ by $w_\gamma$ in the two sums there,
including the square of the second norm. Then
$$
 \begin{aligned}
   [\mathcal P_m^\gamma(\varnothing)]&\le C_{m,\gamma},&
   [\Phi_m^\gamma(\varnothing)]&\le C_{m,\gamma},\\
   [\mathcal P_m^\gamma(f)]&\le P_N L^{-u/4},&
   [\Phi_m^\gamma(f)]&\le P_N L^{-u/8}.                         \tag{1}
 \end{aligned}
$$
In particular **the exponent two itself** costs no polynomial
at the unmeasured end. The constants are uniform in the
remaining depth $N$ for the fixed period and output on the same
terminal plateau. An extra assumption about the spatial
distribution of eigenvectors is unnecessary for (1).

The measured bound on $\mathcal P$ already follows from
Hierarchy since $\ell(t)\le1+\log(1/a)\le C(1+N)$ here.
For the unmeasured bound, the cases $m=0,1$ were treated in
Hierarchy §2. We prove it for $m\ge2$. There are two details.
The one-mark propagation must change its estimate after
passing the physical width. And summing over all vectors
of width indices as if they were independent loses the
pair saving at a two-site collision.

## 2. The gain on the two sides of each width

Use $k$ for the current step and $a_k$ for its physical mesh.
At fixed plateau data $\beta_k\asymp1+k$, $a_k\asymp L^{-k}$.
For every $\epsilon>0$ a fixed power of the current polynomial
$1+b_{k+1}+S_{x_{k+1}}$ is bounded by
$C_\epsilon(1+k)^\epsilon$, by
[Short Distance (1)](../overlap_adjoint_20261205/overlap_short_distance_dec25.md)
and [Interval §§3–4](../overlap_adjoint_20261205/overlap_window_interval_dec28.md).
The same bound applies to $b_k$ and to the nonlinear constants
of [Connected (2)–(3)](../overlap_adjoint_20261205/overlap_division_connected_dec24.md).
Throughout, finite products of these costs are still allowed
an arbitrarily small fixed exponent. Use the homogeneous
constant $C_A\ge1$ of Hierarchy with $C_A<L$. Choose
$\log_L C_A<\alpha<1$ and define
$$
           U_k(i)=\frac{a_k}{1+k}(1+a_k/h_i)^\alpha.
$$
For the one-mark profiles in Hierarchy §2 we have
$$
                         D_k(i)\le C U_k(i).                       \tag{2}
$$
Indeed, for $a_k\le h_i$ keep the entire factor
$1/\beta_k$ from the constant reading in that section.
In the same norm, the difference from the parent value now
obeys
$$
    d_k\le C_A L d_{k+1}
          +\frac{C a_k^2}{(1+k) h_i},\qquad d_N=0 .
$$
This follows by taking the difference of the two profile
values times the **constant child sum**, whose per-anchor
norm is at most $C a_{k+1}/(1+k+1)$. Upon division by the
inhomogeneous scale the ratio is at most $C_A/L$. Hence
$D_k(i)\le C a_k/(1+k)$ on this range.

For $a_k>h_i$ let $j>k$ be the first finer level with
$a_j\le h_i$, which exists since $h_i\ge a_N$. Apply the
first linear estimate with all children to the **actual**
mark from $j$ back to $k$. Its scalar vanishes. This gives
$$
   D_k(i)\le C(C_A L)^{j-k}a_j/(1+j)
            \le C a_k(a_k/h_i)^\alpha/(1+k),
$$
using $a_j>h_i/L$ with the equality case at a mesh allowed.
This is why the coarse-side power can be made strictly less
than one. Only the original profile was propagated.

For a roster $A$ of $l\ge2$ pure marks, divide the recurrence
of Hierarchy §2 by $\prod_{i\in A} U_k(i)$. Each factor has
$U_{k+1}(i)/U_k(i)\le1/L$. Therefore the homogeneous factor
is at most $C_A L^{1-l}<1$. The forcing from strict partitions
is bounded by $C_\epsilon(1+k)^\epsilon$ at every fixed
$\epsilon>0$, inductively using smaller exponents on their
proper parts. The geometric series with this cost at $k+j$
has the same bound at $k$. It follows that the connected
increment and the scalar at extraction, before the root count,
are bounded by
$$
           C_\epsilon(1+k)^\epsilon\prod_{i\in A} U_k(i).
$$
This induction uses the absolute multilinear estimate on
each coefficient of the distinct even variables. It does
not evaluate a power series at a large mass.

## 3. Summation of the extracted terms

At the scale of extraction put $t_i=a_k/h_i$,
$H=\max_{i\in A}h_i$, $T=H/a_k$. As in Hierarchy (4),
including the case $H=a$, the cost after the root count
is at most
$$
 C_\epsilon (1+k)^{-l+\epsilon} a_k^{2l-4}
       \left(\prod_{i\in A} h_i^{-1}
                          \frac{(1+t_i)^\alpha}{t_i}\right)
       \exp(-c T/b_k).
$$
For $t_i\ge1$ the last rational factor in the product is
at most $2^\alpha t_i^{-(1-\alpha)}$. For $t_i<1$ use
$2^\alpha t_i^{1-\alpha} T^{2-\alpha}$ since $1/t_i\le T$.
Absorb $(1+T)^{2l}$ against the exponential, paying at most a
fixed power of $1+b_k$. Thus for some $\rho>0$, reducing
the input exponent beforehand, the cost is bounded by
$$
 C_\epsilon (1+k)^{-l+\epsilon}
         \prod_{i\in A} h_i^{-1} e^{-\rho |k-\lambda_i|},
        \qquad \lambda_i=\log_L(1/h_i).                            \tag{3}
$$
Here we used $2l-4\ge0$ and the fixed factor in $a_k$.
For $0<\epsilon<1$, one has
$1+\lambda_i\le(1+k)(1+|k-\lambda_i|)$. Distribute the
power of $1+k$ over the labels and absorb the resulting
polynomials in the differences into half the exponent.
The sum in $k$ is bounded by a constant times
$\prod_{i\in A} h_i^{-1}\ell(h_i)^{-1+\epsilon}$, uniformly
in the cutoff. At the fixed remaining scale $s$ the same
bound for each surviving roster follows from (2) and its
connected extension because $\alpha<1$. The output evaluation
and fixed unmarked scalar comparison of Hierarchy §2 have no
depth loss. All scalar products partition their labels.
Consequently each eligible bin of Hierarchy §3 has the
unmeasured bound
$$
 q^m\sum_{\mathrm{bin}}[P_s(e_1,\ldots,e_m)]
         \le C_\epsilon\prod_i h_i^{-1}\ell(h_i)^{-1+\epsilon}.     \tag{4}
$$
The random grids use the same widths and the same separation
test. No probability of a simultaneous probe configuration
under the original gauge measure has been assumed.

## 4. Only a mutual pair can cost a single inverse logarithm per site

Use the complete graph on the $m$ **labels** with clipped
distances as edge lengths, including for repeated sites.
Order all edges by length, breaking ties by any one strict
order on unordered label pairs. Let each vertex point along
its first incident edge in this order. Each component has one
directed cycle and it is a mutual pair. Indeed every vertex
has a unique successor, and along the arrows the edge order
strictly decreases until the same edge is used backwards.
Erase one copy of each mutual edge. This is a forest with
one tree per mutual pair. Add arbitrary edges to join these
trees into a spanning tree $\mathcal T$.

We need the estimate, for **any** such tree,
$$
          w_\gamma(\mathbf y)
             \le C_m\prod_{e\in\mathcal T}\psi_\gamma(d'_e).      \tag{5}
$$
For $t>0$ remove from the tree all edges longer than $t$.
In each component a vertex other than its earliest one has
an earlier neighbor within $(m-1)t$ by the clipped triangle
inequality along the path. Excluding the very first vertex,
at most the number of removed edges can have $d_i>(m-1)t$.
Taking $t$ equal to each successive ordered tree length
proves that the $j$-th largest earlier distance among
$i>1$ is at most $m-1$ times the $j$-th largest tree
length. This includes equality and ties. The function
$\psi_\gamma$ is increasing on $(0,1]$, bounded by one,
and $\psi_\gamma(\min(1,Ct))\le C^2\psi_\gamma(t)$ for
$C\ge1$. This proves (5).

Let $\mathcal M$ be the set of mutual pairs and $D$ the
vertices outside them. When the pair is $(i,j)$, both
nearest distances are the length of this edge, so $h_i=h_j$.
On the forest, each such edge contributes only once and each
vertex of $D$ contributes its own edge. The added edges
can be dropped on the upper side. In particular
$$
 w_\gamma(\mathbf y)\le C_m
    \prod_{(i,j)\in\mathcal M} h_i^2\ell(h_i)^\gamma
    \prod_{i\in D} h_i^2\ell(h_i)^\gamma .
$$
For each possible pattern restrict to the eligible tuples
in this pattern, paying the full positive bound (4) of its
bin. Each pair in the resulting estimate has just one
width to sum, with price $\ell(h_i)^{-2+2\epsilon+\gamma}$.
Each other label has price
$h_i\ell(h_i)^{-1+\epsilon+\gamma}$. Choose
$2\epsilon<1-\gamma$. The first sum converges by the
ordinary inverse power series and the second geometrically,
uniformly in the starting cutoff of the dyadic widths.
There are finitely many patterns at fixed $m$. This proves
the unmeasured $\mathcal P$ bound in (1).

Removing earlier vertices only increases the remaining
distances, so the assignment inequality of Hierarchy §5
applies unchanged to $w_\gamma$. This proves the two
$\Phi$ estimates in (1). No conclusion at $\gamma=1$
is used. Already a single mutual pair in (4) would require
another improvement there.

## 5. Consequences for near contacts and sharp rows

For every $R\ge1$ restrict the unmeasured sum to tuples with
a pair at clipped distance at most $e^{-R}$. Some insertion
has $d_i\le e^{-R}$. The bounds of (1) at $\gamma=0$ on
this restricted sum improve to
$$
       C_\gamma (1+R)^{-\gamma}\quad\text{for }\mathcal P,
       \qquad C_\gamma(1+R)^{-\gamma/2}\quad\text{for }\Phi .
$$
For the second claim compare the two sums of squares on
each draw before integration. This applies to arbitrary
partial diagonals and uses the original single divisor.

In [Words (1)–(3)](words.md) replace the inverse power by
$\psi_\gamma(d')^{-1}$ and the weight by $w_\gamma$.
The same proof works with (1) since these inverse weights
are decreasing and the last-coordinate factor only sees
earlier sites. In particular, uniformly bounded normalized
row norms and uniformly bounded spatial prices at $\gamma=0$
suffice for a uniform **sharp** unmeasured variation, and the
logarithmic relaxation just proved is allowed as well.
For instance the ball bound on each required cyclic span
$$
 \|\mathbf1_{B(y,t)}l\|^2\le C t^2\ell(t)^{-\eta}\|l\|^2,
        \quad a\le t\le1,\quad\eta>0
$$
suffices with $\eta+\gamma>1$, by summing annuli.
This includes all ties, every retained coefficient and one
completely unrestricted normalized row as in Words. If
there are high spectators evaluated by pairing rather than
by the full-span test, keep the high costs specified there.
The discrepancy bound is still rapid with the allowed
growing spatial prices.

These results do not show that the actual entire spectral
family of a given row has such a spatial price, or remove
the size factor for the actual comparison rows in Words §1.
The logarithmic gain concerns **physical separations of the
microscopic coordinates**. It is not a continuity bound in
spectral height.

Signed by OpenAI Codex GPT-6 under Li Botao.
