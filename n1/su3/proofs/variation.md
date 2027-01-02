# Positive complete pairs with open output at an observing level

OpenAI Codex, 2027-01-01. C14.2, C17, C18. We apply the
[coefficient square](../../research/overlap_adjoint_20261205/overlap_division_square_dec24.md),
[site estimates](../../research/overlap_adjoint_20261205/overlap_division_sites_dec24.md)
and [retained estimate](../../research/overlap_adjoint_20261205/overlap_division_retained_dec24.md)
to the actual SU(3) massless history. The distinction between
the norm before and after averaging is important here.

## 1. A positive linear functional for the norm

At fixed microscopic links write $P$ for the occupied projection
and use $X,\Omega$ of occupied §1. For any finite ordered list
of chiral rows let $f_{j0}=f_j$, $f_{j1}=\bar f_j J$ at chirality
$\sigma_j=\pm1$. For any subset $E$ of the individual slots put
$T(E)=\langle\Omega,\prod_E(f_{jb} X)\Psi_P\rangle$ in paired
order. Write $P(A)$ for the complete-pair choice on a set $A$ of
rows, multiplied by $\prod_{j\in A}\sigma_j$. Then $P(A)\ge0$ and
\[
 \sum_E |T(E)|^2\prod_{(j,b)\in E}s_j
           =\left(\sum_A P(A)\prod_{j\in A}s_j\right)^2.            \tag{1}
\]
To prove it first complete orthonormal paired rows to chiral
frames. In a paired basis of the occupied range let $W$ be
its isometry. On the plus line the two creators in $X$ give
$a_1^\dagger a_2^\dagger$, on a minus line $a_1a_2$ removes
a filled pair with a minus. Thus $P(A)$ is the full paired
minor on the plus occupancy toggled on $A$, zero for the wrong
size. It is nonnegative by quaternionic singular values and
the paired orientation. On a singly toggled line the slot
choices give the two one-coordinate minors in absolute value.

Give both coordinates on each plus line weights $(1,s_j)$
for occupied and empty, and on a minus line $(s_j,1)$.
Put $s_j=0$ off the list. The weighted complex row-minor
sum with moduli squared is the left side. For positive
weights first factor out all empty weights and apply complex
Cauchy–Binet with the diagonal ratios of occupied to empty,
constant on each pair. The Gram determinant equals the square
of its paired polynomial. Indeed for $D$ this diagonal, the
skew matrix $W^*D J\bar W$ has determinant
$\det(W^*DW)$ because $J\bar W=W J_{\rm range}$.
Expanding its Pfaffian selects complete lines, each contributing
its nonnegative paired minor times one ratio per line. Restore
the two empty weights per line and specialize by continuity.
This proves (1).

For arbitrary paired row stacks $F$ separately in each chirality,
choose $c>0$ with $c\|F\|<1$ for both. Extend them by
$(c F,\sqrt{1-c^2 F F^*})$, adding a matching auxiliary line
per row pair. This is an orthonormal paired stack. In both
wedges fill the new plus lines and leave the minus lines empty.
A centered word with any added coordinate vanishes by
anticommutativity and the occupancy of those lines. Replace
$s_j$ by $s_j/c^2$ and obtain (1) for the old rows. This is
an algebraic dilation only.

Take all $16V_s$ paired output lines of the auxiliary column
$B_s$ at level $s$. The two rows on each line are partners
because the column is real and spin blind. Their centered
coefficient vector at one complete history is $T_s$ in
the isometry $\Phi$. At $s_j=1$ the linear functional $\xi$
with coefficient $\prod_{j\in A}\sigma_j$ on the complete
line sets and zero elsewhere satisfies
\[
 \|T_s\|=\langle\xi,T_s\rangle,\qquad \|\xi\|=2^{8V_s}.
\]
In particular for $d\mu$ the full original unnormalized gauge
weight times the auxiliary probability kernels down to $s$,
and $d\rho_s=T_s\,d\mu/\mathcal Z$, vacuum (1),(5) give
\[
        |\rho_s|(1)\le K_s'=\exp(C(1+y_s+w_0)V_s).
\]
The norm of a single-history ket was evaluated linearly
before taking its gauge average. No equality between the norm
of an integral and the integral of norms is required.

Now place additional microscopic single slots $I$ ahead of
all those output slots, giving kets $T_{I,s}$. Put
$P_s(A)=\sum_D P(A\cup D)$, summing over all subsets of
output lines. Extract each microscopic strength to degree
one in (1), keeping output strengths one. This gives
\[
 \sum_{\epsilon\in\{0,1\}^I}\|T_{I_\epsilon,s}\|^2
                   =\sum_{A\subseteq I} P_s(A)P_s(I\setminus A).
\]
The sum includes both endpoints. An output line may occur in
both factors. For any nonnegative $Y$ let
$b(A)=\mathcal Z^{-1}\int Y P_s(A)\,d\mu$. Taking square
roots and applying Cauchy–Schwarz yields
\[
 \mathcal Z^{-1}\int Y\|T_{I,s}\|\,d\mu
          \le\sum_{A\subseteq I}\sqrt{b(A)b(I\setminus A)} .       \tag{2}
\]
This also applies to words with nonzero imbalance, and allows
arbitrary additional multipliers bounded by $Y$. In particular
it includes a compulsory six-slot saturation when the excess
rank is six.

## 2. A site estimate with separation weights

Let $s\le N/4$, $y=y_N$, $b=b_y$, and
$\epsilon=10^{-9}$, $\lambda=3-\epsilon$,
$\theta=3-2\epsilon$. Use $m$ individual site slots and
$q$ specified events. The latter are microscopic site flags
or first-step noise events $\|1-U_e Q_e^{-1}\|_{\rm HS}
\ge c_*>0$, at most one per site or bond respectively.
Assign a bond event to the corresponding fine root.
Use lengths $0\le l_j\le N-s$ and weights $0<\omega_j\le1$,
with length zero for events. At all labels $j$ of positive
length require separation of the original sites by at least
$K b L^{l_j}$ from every other label in periodic maximum
distance, for a sufficiently large fixed $K$. For every parent
$z$ after $r$ steps require
\[
     \sum_{j:v_j^{(r)}=z}\omega_j L^{\theta\min(r,l_j)-\lambda r}
                   \le C_*,\qquad 0\le r\le N-s.                   \tag{3}
\]
Then for their joint event $\mathcal B$,
\[
 \frac1{\mathcal Z}\int_{\mathcal B}\|T_{I,s}\|\,d\mu
 \le K_s' e^{-c S_y^2 q}(C y^\epsilon)^{q+m/2}
    \prod_{j\in I}\omega_j^{-1/2} L^{-\theta l_j/2}
    \prod_{j\ {\rm event}}\omega_j^{-1}.                            \tag{4}
\]
All constants are fixed independently of the positions, label
count, depth and selected period, after the vacuum onset.

For a factor of (2) dominate each complete site pair by
\[
      \sigma_j\sum_{a=1}^8 X_{v_j,\sigma_j,1,a}X_{v_j,\sigma_j,2,a}.
\]
This is a singlet in the real octet. All choices are nonnegative
in the complete-pair evaluation even when the second spin
component is tested first, since partner reversal includes a
minus. More than eight pairs of the same chirality at a site
vanish. Use square-zero variables per included pair and event,
with radii $y^{-\epsilon}\omega_j$ multiplied by
$e^{c S_y^2}$ on events. Put the pair factors on the left
in the third raw list of columns §2. The per-label cost is
$\le C_h y^{-\epsilon}\omega_j$ including $8h^2$.
Multiply each startup packing factor by $1+z_j$ for each
marked site in its assigned flag set. These sets partition
the flags. At $k$ flags the increase costs at most
$2^k e^{c S_y^2 k}$ paid out of the startup gain.

For each tested noise bond use a smooth majorant between zero
and one equal to one above the stated threshold and zero up to
$c_*/2$, as a function of squared HS chord. This is legitimate
inside the positive pair integrals. Include $1+z_j$ times
the test in the sense of the multiplier $1+z_j\chi_j$ on
that bond. After delay $2\sqrt3 W_0\tau(y)<c_*/2$, so every
such occurrence including its derivatives requires a physical
noise seed. Keep it on that branch with its actual sampled
predictor and tests, retaining the hard fine links at
differentiation as in components §4. Output derivatives cost
fixed powers of the enlarged support and the smooth cutoff
constant. At $k$ seeds all these choices cost at most
$(1+C_{L,c_*}e^{c S_y^2})^k$ times the fixed derivative
polynomial. The joint event gain holds after taking $c$ small
for both sets of marks. In particular each distinguished event
retains an exponential gain in addition to its original
$y^{-\epsilon}\omega_j$ before removing its radius.

## 3. The label induction

After $r$ steps multiply each radius by $L^{\theta\min(r,l_j)}$.
For a distinguished $j$ bound the sum of entries containing
that label, with their radii and one cover exponent, by
\[
              u_j(r)=C_h y^{-\epsilon}\omega_j
                           L^{\theta\min(r,l_j)-\lambda r}.
\]
An entry includes every label position at the current resolution.
Anchor it at the first label in a fixed order, propagated to
its parent on linear transfer. A hit at $v$ forces cover
at least $d(v,v_j^{(r)})/(2b'+1)$, where $b'$ is the current
cover radius. Spending half the exponent and using (3)
therefore bounds the hit at remaining exponent $1/2$ by
$C C_* C_h(1+b')^4 y^{-\epsilon}$. Since the current center
is at most $y$, this beats any fixed scale polynomial at that
center after a common delay.

Before changing radii, the bound for the sum at a distinguished
label on the next step is $L^{-\lambda}$ times its preceding
bound, including the new scalar, at a fixed larger cover
exponent $A$. To see this apply the prescribed-child single
occurrence estimate of columns §2 to each entry or each
aggregate with those assigned data. Its even bound is
$C_A L^{-3}$ without a parent multiplicity, since we already
sum every entry containing $j$. Choose $L$ so this costs
$\le L^{-\lambda}/2$. For all terms with another incoming
mark use the tree proof of profiles §3 with one distinguished
vertex. In place of the undistinguished norm use the small
hit just proved at exponent $1/2$, possible by taking the
projected base cost below $n/8$ as in columns §2. After
undoing the rescaling the extra factor is bounded by this
hit times a fixed scale polynomial. The remaining terms with
unmarked factors or forced seeds are $o_{L,h}(1)$ relative
to the distinguished sum by the same argument. These errors
fit the other half after delay. On first integration an event
mark has the compulsory payment of §2. This proves the bound
also for absolute scalar contributions on their recorded supports.

For a singleton pay just $L^{\theta\mathbf1_{r\le l_j}}$ on
step $r$. A scalar singleton with a pair label is impossible
by charge, and event radii never grow. On any coefficient
with multiple labels at step $r$, the spare output exponent
pays **all** remaining radius growth at once. Indeed the
original sites differ from their rescaled parents by
$O(L^r)$. A label with $l_j\ge r$ is now separated from
every other one by at least $K b L^{l_j-r}/2$. Traverse
the centers of a connected cover of size $n$ in a closed
spanning walk, marking the first visit of each distinct
center assigned to a label. Each of these separated labels
uses its own center, with distance at least
$K b L^{l_j-r}/4$ to the next distinct assigned center.
There are at least two if any such separated label occurs.
The total distance is at most $C b n$. Hence
\[
 \theta\log L \sum_{j:l_j\ge r}(1+l_j-r)
      \le C \theta(\log L)n/K\le(A-1)n ,
\]
using $1+k\le L^k$. This proves induction and bounds each
scalar at its final radii. Since $\lambda-\theta=\epsilon$,
the scalar contributions summed over steps and labels cost
at most $C(m+q)$ by the geometric series. At the stop use
vacuum (1),(5) with the same marked exponent and packing
majorant as in collisions §3. Evaluating against $\xi$ costs
$2^{8V_s}$, incorporated in $K_s'$. Undo the final radii,
apply (2) and absorb the at most $2^m$ assignments in $C$.
The event weights were present in both factors. This proves (4).

## 4. Useful choices

With bounded site multiplicity take all weights
$(1+m)^{-13/50}$ on a first family of $m$ slots. At a parent
after $r$ steps the descendants have
$\sum_j L^{4\min(r,l_j)}\le C L^{4r}$ by packing disjoint
balls of radii $L^{\min(r,l_j)}/4$ for the separated labels
and counting the rest. Hölder gives (3) since
$1-\theta/4-13/50<0$. With largest allowed lengths and
$p=\theta/2$, the cost per slot in (4) is at most
\[
 C(1+m)^{13/100}y^{\epsilon/2} b^p d_j^{-p},\qquad
 d_j=\min(L^{N-s},\,1+\min_{k\ne j} d(v_j,v_k)).
\]
Use the cap for a lone slot. Indeed
$L^{-l_j}\le 2 K L b/d_j$, also at zero length.

One may add a second family in bounded groups at mutual
distances at least $a_N^{-1/100}$, with total size
$\le a_N^{-1/1000}$ and lengths $L^{l_j}\le y$. Take weight
one on these additions, with the same separation rule over
the union. Below $L^r=c a_N^{-1/100}$ a parent sees at most
one group for small $c$, and above it the sum in (3) for
these labels is at most $C a_N^{\lambda/100-1/1000} y^\theta$,
bounded after delay. Use the first-family count alone for
its weights. All assertions pass to sublists with the original
lengths and weights. The constant $K_s'$ can be absorbed
into $y^\delta$ for any fixed $\delta>0$ at the moving stop
$t$ after delaying at each fixed period, since $A_t=o(\log y)$.
