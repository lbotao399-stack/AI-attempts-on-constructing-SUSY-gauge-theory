# Predicting straight passages simultaneously at all binary lengths

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.1 at C18 and D01. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [two buffers (1)](overlap_thermal_probe_bridge_dec24.md),
[stopped entropy (1)](overlap_thermal_probe_entropy_dec24.md),
[rotation loss (1)–(3)](overlap_thermal_probe_rotation_dec24.md)
and [outside (1)–(2)](overlap_thermal_probe_outside_dec24.md)
through **7a98d600b8d9285b9565c39e9dc486d11e66b9fe**.
Keep the original positive exponential mass range, the
thermal period, $L=\lceil\beta\ell^2\rceil$,
$d=\lceil C_1\beta^{23/16}\rceil$ and $\ell=1+\log\beta$.
Below write
$$
             \delta=\ell^{35}\beta^{-1/2},\qquad
             \eta=\ell^{53}\beta^{-21/16}
$$
for the two costs per transverse line.

## 1. What is predicted

Fix an axis and a parity of the sum of transverse coordinates.
There are $p=N^3/2$ lines of this parity.
Take $2^k$ windows of $L$ consecutive axial bond starts with
spacing $16d$ between their first starts and $16d\,2^k\le N/4$.
Free just their axial links on the chosen lines. Denote the
entire exterior by $W$. At height $h$ group windows in successive
blocks of $2^h$, starting with the first. A block $J$ uses
all the free bonds of its windows, denoted by $X_J$, with
$X_{J,i}$ those on line $i$. Its complete exterior is $W_J$,
including all other windows. Let $U_{J,i}$ be the **full**
fundamental product from the first start through the last
bond of $J$ on line $i$, with all intervening bonds included.
Those between windows are in $W$. Spin signs can be kept
outside these products.

Order the $p$ lines once. At a block use the actual law given
$W_J$ and the earlier lines $X_{J,<i}$ of this block.
Optionally include the outside Gaussians $z_J$ of outside (2)
for this block. Take $E_1$ to be its span of sites enlarged
by $d$ slices at both ends, followed on each side by the
two length-$d$ buffers, with $E_2$ the remaining interval.
Each auxiliary experiment is at the **original** field. Write
$$
 v_J=\frac1p\sum_{\substack{i\\\mathrm{lines}}}
 \mathbb E_m\left\|\mathcal L_m
   (U_{J,i}\mid W_J,X_{J,<i},z_J)-dg\right\|_{\rm TV}^2 ,
$$
omitting $z_J$ in the unobserved case. Here $\mathcal L_m$
denotes conditional probability and $dg$ probability Haar.
Use variation distance equal to the supremum over events.
For $\overline v_h$ the mean of $v_J$ at height $h$,
$$
 \boxed{\displaystyle
     \sum_{\substack{0\le h\le k\\\mathrm{heights}}}
          \overline v_h\le C\big(\delta+(k+1)\eta\big).}            \tag{1}
$$
In particular the whole sum tends to zero for $k\le C\beta$.
For a fixed order, fixed number of probes and the same
relative exterior projection, translations along the axis
make all $v_J$ at each height equal. Thus for any $1\le j\le k$
some length at or below height $j$ has squared cost at most
$C(\delta/(j+1)+\eta)$. The result is for the whole product,
not an assertion of independence of all its fine bonds.

## 2. Initial divergence to Haar

First condition on $W$ and all free bonds on lines earlier
than $i$ across **every** window. Denote this information
by $\mathcal F_i$. For a single window $J$, the average
over lines of the conditional divergence of $X_{J,i}$
from its pure bond product given $\mathcal F_i$ is at most
$C\delta$. Indeed $W$ fixes every staple, and giving all
the other windows as well can only increase this average
by convexity. Then apply the chain rule on the window
and stopped entropy (1) for $L+1$ slices, discarding the
other links of that interval first.

We check the change of reference on projecting each line
to its product. Let $q_i$ be the corresponding pure product
density relative to Haar at the fixed exterior. If at least
$L/2$ bonds satisfy the good six-staple test, then
$$
        \|q_i-1\|_\infty\le C\beta^{3/2} e^{-c L/\beta}.
$$
Indeed split the line into two runs each containing at least
$L/4-1$ good bonds. The Plancherel estimate in
[straight products §2](overlap_straight_grid_dec22.md),
blob **e9d4e6e78cc72e85cda82244e4c20c289faf3ce4**,
bounds each density minus one in $L^2(dg)$ by
$C\beta^{3/4}e^{-cL/\beta}$. Convolve and use Cauchy–Schwarz.

For the complementary case use the first bond of the
window. For a face $f$ let $E_f=1-\operatorname{Tr}(U_f)/2$,
$s_*=1-\cos(4\arcsin(1/480))$ and $s_f=s_*-E_f$.
Fix $0<\tau<s_*/2$ sufficiently small that a bad bond
requires an incident face with $E_f\ge\tau$.
By the all-mass [inverse margin (3)](overlap_exponential_collar_dec23.md),
blob **b2992d3ce5f874933a5f6688bbd3dae6b4e2951b**,
the probability of the complementary case is at most
$C\ell^2\beta^{-3-1/100000}$ by counting failed bonds.
For the six faces meeting the first bond set $s_0$ to
their least actual margin. On a Haar ball of radius $c s_0$
about its actual value these six margins are at least $s_0/2$,
by the uniform Lipschitz bound on the deficits.
By [the angular estimate (1)](overlap_collar_rotations_dec20.md),
blob **ba8a4f4d97f1eb172060d15c3628e468d742a527**,
and positivity away from the boundary, the product of their
collars is at least $e^{-C/s_0}$ on this ball. After removal
of constants the Wilson weight there is at least $e^{-C\beta}$.
The ball volume is at least $c' s_0^3$. Therefore the log
supremum of the normalized first-bond density, and hence
also that of $q_i$, is bounded by
$$
 C\left(1+\beta+
       \sum_{\substack{f\ \mathrm{incident}\\ E_f\ge\tau}}1/s_f\right).
$$
This pointwise bound can use the actual first bond even
though the density itself uses only the exterior.
By inverse margin (3) its mean on the complementary case
is at most $C\ell^2\beta^{-2-1/100000}$.
All margins used here are positive almost surely.

Data processing followed by adding the conditional integral
of $\log q_i$ thus gives
$$
 \frac1p\sum_{\substack{i\\\mathrm{lines}}}\mathbb E_m D_{\rm KL}
    (\mathcal L_m(U_{J,i}\mid\mathcal F_i)\Vert dg)\le C\delta .
                                                                         \tag{2}
$$
At any fixed cutoff the conditional joint divergence for
one line's entire list of window products is finite.
Indeed $p_m$ is bounded above and bounded away from zero
on the pure support, and the pure product has bounded
density for each fixed admissible set of staples. Its
averaged log cost is finite by the same argument.

## 3. A cut through the list of windows

For a block $J$ let $X_{-J}$ be all free bonds outside it.
By the two buffers surrounding its span,
$$
                 I_m(X_J:X_{-J}\mid W)\le C p\eta .                \tag{3}
$$
The $16d$ start spacing and $L<d$ put the other free bonds
in $E_2$ at margin at least $d/4$. The span bound handles
the wrap. An empty complement has zero cost.

For clarity let $A_i=X_{J,i}$ and $B_i=X_{-J,i}$.
In the chain rule for the divergence in (3) use the order
$(A_i,B_i)$ by line. At each line the reference conditional is
the product of the law of $A_i$ given $W,A_{<i}$ and that of
$B_i$ given $W,B_{<i}$. Splitting off both marginal divergences
gives
$$
 \sum_{\substack{i\\\mathrm{lines}}}
              I_m(A_i:B_i\mid\mathcal F_i)\le C p\eta .            \tag{4}
$$
For a pair of adjacent child blocks use (4) with $J$ the
first child. Their two product variables on line $i$ are
functions of $A_i,W$ and $B_i,W$ respectively. Their
conditional mutual information averaged over lines is
therefore at most $C\eta$. This uses a cut of one child from
**all** remaining windows before dropping any variables.

Apply rotation loss (3) under $\mathcal F_i$ to the
ordered products along line $i$, with the actual frozen
connectors. Average in the law and over lines. Equations
(2), (4) and Pinsker at height zero prove (1) with conditioning
$\mathcal F_i$ at every node.

## 4. Returning every unused link

At a node the desired conditioning without the probe adds
all of $B$ to $\mathcal F_i$. The sum of expected divergences
of the updated $A_i$ laws from their $\mathcal F_i$ predictions is
$$
 \sum_{\substack{i\\\mathrm{lines}}}
        I_m(A_i:B\mid W,A_{<i},B_{<i})
 \le\sum_{\substack{i\\\mathrm{lines}}}
        I_m(A_i:B\mid W,A_{<i})
            = I_m(X_J:X_{-J}\mid W).
$$
The inequality removes a nonnegative chain term since
$B_{<i}$ is part of $B$. Giving $z_J$ next costs in sum
$I_m(X_J:z_J\mid W_J)\le C p\eta$ by outside (2).
Project to the line product and use Pinsker and the squared
triangle inequality. Thus the squared variation with the
required conditioning is bounded by a fixed multiple of
the previous one plus $C\eta$ after averaging over lines.
This comparison is performed **once on each marginal**
after the entropy sum. It does not multiply a constant
at successive heights. This proves (1).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
