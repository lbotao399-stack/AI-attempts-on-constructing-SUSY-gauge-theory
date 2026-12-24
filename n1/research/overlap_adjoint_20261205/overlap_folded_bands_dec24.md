# A local upper bound with the free cost on rejected cubes

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C14.1, C18 and D01.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Input main **e83e3c34c00a9a8dab7eb83c2b98f9b35fdb4e46**.
Earlier inputs use this main except for the one-axis proof at
**0827b8adb2ebfaeb7fdf425a54f1e714f890d3b0**.
Use [the original law](overlap_thermal_flow_target_dec24.md)
and [the subtracted scalar (1)–(2)](overlap_thermal_flow_comparison_dec24.md),
blob **24c348dbb979c0f515eec12422522ff5ef82ed31**.
The aim is to estimate the probability there. We first remove
all dependence on low eigenvectors in the rejected cubes.

## 1. Signed decomposition before any restriction

Keep $N=32\cdot3^i$, $V=N^4$, $\beta=4/g^2$ comparable to
$\log N$, $\ell=1+\log\beta$, periodic gauge and space spin,
antiperiodic time. On the support of the
[positive gauge product](gauge_weight.md), write $A=\Gamma D$,
with spin chirality $\Gamma$ and the
[November half overlap and sign](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L14-L64).
Let $h_*$ be the largest power of two through $\beta^{19/25}$,
$s=1/h_*$ and $B_y=y^2/(A^2+y^2)$. For spectral variable $x\ge0$
use
$$
 b_y(x)=\frac{y^2}{x^2+y^2},\qquad
 f_y(x)=\frac14\left(\log(x^2+y^2)-b_y(x)-b_y(x)^2/2\right).
$$
The subscript $\mathrm f$ below means evaluation on identity links
with the same seam. At each dyadic length $1\le h\le h_*$ define
the following operator on all spin and color slots,
$$
 \begin{aligned}
 L_1(U)&=f_1(|D|),\\
 L_h(U)&=-\int_{1/h}^{2/h} B_y^3\,\frac{dy}{2y}
                                                 &&(h\ge2),\\
 W_s(U)&=\operatorname{Tr}\big(f_s(|D|)-f_s(|D_{\rm f}|)\big)
      =\sum_{\substack{1\le h\le h_*\\{\rm dyadic\ lengths}}}
                       \operatorname{Tr}(L_h(U)-L_{h,\mathrm f}).
 \end{aligned}                                                       \tag{1}
$$
The sign follows from $y\partial_y f_y=b_y^3/2$, including at zero.
We use the positive Majorana orientation
$p_m=\operatorname{Pf}(CD_m)=|\det D_m|^{1/2}$ with charge $C$,
$D_m=m+(1-m)D$. The quarter logarithm in (1) is fixed by this
choice of exponent.

For each $h$ take the least ternary power $D_0\ge h\ell^4$.
Partition the torus into cubes $B$ of $D_0$ sites per axis.
Use the concentric cube $Q$ of $9D_0$ sites per axis on a lift.
Both $D_0$ and $9D_0$ divide $N/2$ eventually. Use $\chi_B$ for
multiplication by the site indicator with spin and color identity.
Let $U^Q$ be the following extension of the internal links of $Q$
to the original torus. Fold each coordinate independently by the
periodic list
$$
 0,1,\ldots,9D_0-1,9D_0-1,\ldots,1,0
$$
starting at that lower face of $Q$. Use the product map on sites.
A bond has its oriented image link, or identity for a stationary
step. The seam on fermions stays fixed. Put
$$
    F_B(U)=\operatorname{Tr}\chi_B(L_h(U^Q)-L_{h,\mathrm f}) .
                                                                    \tag{2}
$$
We include $h$ in the label $B$ if the same cube occurs twice.
An internal site rotation extends by this same map, so (2) is
invariant under all internal gauge changes, including at the walls.
Every elementary square under the fold is an original face with
possible change of base and orientation, a retracing or a constant.
Thus both fields have the full
[Wilson gap](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Gap.lean#L128-L215)
on the original support.

Uniformly on that support, for every fixed $P>0$,
$$
 \left|\operatorname{Tr}\chi_B(L_h(U)-L_{h,\mathrm f})-F_B(U)\right|
                    \le C_P |B|\beta^{-P},\qquad
 F_B(U)\le C\ell^{16}.                                               \tag{3}
$$
Here $|B|$ counts sites. For the second assertion use
$L_h(U^Q)\le0$ at $h\ge2$. The free diagonal is bounded in
absolute trace by $C h^{-4}$ by summing
$\min(1,(2/(hx))^6)$ against the free count $CVx^4$ and using
translation invariance of the trace. For $h=1$ both terms are
bounded per site, since $0\le |D|\le1$. There is no absolute
estimate by $C\ell^{16}$ for the interacting low band in this
argument.

To prove the first assertion use the fixed two-contour integral
for the Wilson sign, with contours surrounding the respective
intervals $[1/\sqrt2,7]$ and $[-7,-1/\sqrt2]$. Conjugation by
the exponential of a small constant times any real 1-Lipschitz
site function changes the Wilson stencil in norm by at most
a constant times that exponent coefficient. This follows from
its eight unit hops and a row and column sum bound. The inverse
identity on the contours therefore gives exponentially decreasing
blocks of both resolvents and the same conjugation bound for the
sign. The difference of the two signs has between its two
contour inverses a stencil difference supported on bonds leaving
or exterior to $Q$. Consequently the difference of the two $A$'s
after multiplication on the left by the projection within
$2D_0$ of $B$ has norm at most $C e^{-cD_0}$. Use the inverse
identity also at $\pm\mathrm i y$ for the two Hermitian $A$'s.
Each inverse has norm at most $1/y$ and conjugated norm at most
$2/y$ for exponent coefficient $c y$, by decreasing $c$.
A difference of products representing $B_y^3$ has seven inverses
in the telescoping difference and factor $y^6$. On the near part
use the stencil comparison just obtained. On the far part move
the weight from $B$ to the difference. This gives a bound
$C y^{-1}e^{-cyD_0}$ for the operator difference restricted on
the left to $B$. For $L_1$ use the analytic function of $A$
given by $f_1$ with $x^2$ replaced by the square of the complex
argument on a fixed contour enclosing $[-1,1]$ inside
$|\operatorname{Im}x|<1$. Integrate, sum the diagonal blocks
and use $D_0/h\ge\ell^4$. The argument never changes the spin
structure of the original operator.

## 2. Estimates on a passing cube

Fix a constant $D_1\ge 12$ and set $q=\ell^{D_1}/\sqrt\beta$.
Let
$$
 u_Q=\max_{\substack{I\ {\rm internal\ rectangles\ of}\ Q\\
                         {\rm both\ sides\ positive}}}
                     \frac{|1-U_I|}{q\sqrt{L_I}},
$$
with $L_I$ the longer side and the fundamental quaternion chord.
Use $\theta_Q=\min(1,(2-u_Q)_+)$, where positive part is denoted
by a subscript $+$. If $u_Q<2$, (2) is defined solely by the
internal field even when links far away are arbitrary. In that case
$$
 |F_B|\le C\ell^{C} h q^2,\qquad
       |\partial_e F_B|\le C\ell^C h^{-3}\sqrt h\,q                 \tag{4}
$$
in any unit right-translated link direction. The constants in
the log powers can be taken independent of $D_1$ for sufficiently
large $\beta$ depending on $D_1$.

Indeed the local averaging argument of
[segment frames §§2–3](overlap_path_frames_dec20.md), with
$2q$ in place of $K\sqrt{\ell/\beta}$, gives internal logarithms
$X$ satisfying
$$
 \left|\sum_{e\in I\ {\rm bonds}} X_e\right|
        \le C(q\sqrt j+j q^2\ell)\le C' q\sqrt j
$$
on each straight run of length $j$ in $Q$. Its smallness
hypothesis holds since $q\ell\sqrt{9D_0}=o(1)$.
In the extended frame the logarithms are the same, their
negatives or zero. Deleting the stationary steps and successive
inverse pairs as for [one time axis §2](overlap_folded_count_dec24.md)
gives this bound on every straight run of length at most $h$.
The frame is held fixed in differentiating at this configuration.

Scale every internal $X_e$ by a complex number $z$ through
radius $c/(q\sqrt h\,\ell)$, with $c$ sufficiently small.
Use inverse reverse links, the bilinear continuation of the adjoint
action and the fixed sign contours. On this disk
[the band estimates (1)–(5)](overlap_thermal_flow_bands_dec24.md),
blob **a3c02be89b03158744d5cc2630cf98a48339f5ed**, give
$|F_B|\le C\ell^C$ and $|\partial_e F_B|\le C\ell^C h^{-3}$
for a **single copy** of the bond in the derivative. For the
first estimate use $|B|\le C h^4\ell^{16}$. At $h=1$ the same
claims follow from the fixed contours and the localized varied
hop between two exponentially decreasing inverses. A fixed
right-translated variation on the inverse orientation acquires
a bounded adjoint action on the complex disk.

For an internal bond the derivative sums over all copies.
At distances beyond $3D_0$ from $B$ the above proof of locality
uses exponent $c'/(h\ell)$ instead, since band (2) gives the
inverse norm $C h\ell$ in the complex disk. Each differentiated
bond gives at most
$C|B|(h\ell)^C e^{-c'\mathrm{dist}(e,B)/(h\ell)}$
using its localized sign derivative on the contours.
Summing over even **all** bonds outside this distance costs
less than any power of $\beta^{-1}$ by the polynomial ball
count. All other copies together contain at most one image
of the chosen bond. This proves the two disk bounds.
At zero links in the chart the first variation vanishes by
common color conjugation and absence of an invariant linear
form on the adjoint Lie algebra. Thus the scalar has zero
constant and linear coefficients and its differentiated value
has zero constant coefficient. Cauchy's estimate proves (4).

## 3. Rejected cubes in the unrestricted integral

Set $F=\sum_{h,B}\theta_Q F_B$, summing over the stated dyadic
lengths and their partition cubes. Define the summand to be
zero at $u_Q\ge2$. It is bounded and Lipschitz at each cutoff.
For $0<c_1\le1$ let $J(c_1)$ count the cubes with $u_Q\ge c_1$
with multiplicity over lengths. Then
$$
 \boxed{\begin{aligned}
 W_s&\le F+C\ell^{16}J(1)+C_P V\beta^{-P},\\
 |W_s-F|&\le C_P V\beta^{-P}\qquad\text{if }J(1)=0,\\
 \log\mathbb E_{\rm g}\exp(c_2\ell^{2D_1-1}J(c_1))
                 &\le C_P V\beta^{-P}.
 \end{aligned}}                                                       \tag{5}
$$
Here $P$ is arbitrary and $c_2>0$ depends on $c_1$.
The first two bounds follow from (3), using
$(1-\theta_Q)F_B\le C\ell^{16}\mathbf1_{\{u_Q\ge1\}}$.
Enlarge $P$ to absorb the number of levels.

For the last bound split the centers at each length by residues
modulo $81D_0$ in each coordinate, with at most $81^4$ classes.
The corresponding cells of $81D_0$ bonds, with the common
half-step rounding, divide the thermal torus and have even
counts. They contain $Q$ and the closed short-side neighborhood
of every possible witness rectangle strictly inside. For any
$j$ specified cubes in one class use
[the pure perimeter estimate (1)](overlap_path_perimeter_dec20.md)
on a witness for each. The joint failure probability is at most
$$
    (C(9D_0)^8)^j\exp(Cj-c c_1^2\ell^{2D_1}j)
         \le \exp(-c'\ell^{2D_1}j)
$$
by expanding over the possible witnesses. Expand the product of
$1+(\exp(c'\ell^{2D_1}/2)-1)\mathbf1_{\{u_Q\ge c_1\}}$
over the class. Its log expectation is at most
$C V\exp(-c'\ell^{2D_1}/2)$. Hölder across the bounded number
of classes and at most $C\ell$ levels proves (5).
There is no change of probability in (3)–(4), and only pure
probability in the last line of (5).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
