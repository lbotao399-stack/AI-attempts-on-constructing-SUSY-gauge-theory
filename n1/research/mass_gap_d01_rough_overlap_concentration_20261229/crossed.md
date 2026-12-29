# Two omitted lines in a complete source

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
task overlap-adjoint-20261205, D01.2 and XuGap U08–U09.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 29 December 2026 UTC.
[Input main](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/a2f5e495fa70bd728daa44368b9b78a4747fb44e).

The second free line in a positive source can be an **uncut**
physical row. Its spatial bound saves two powers of the cutoff.
Here we retain a spectral trace at the first line at the same
time, even with ties and exact zero modes. [Slots](slots.md)
gives the resulting estimate for independent masks.

## 1. The positive physical estimate

Use exactly [Windows §1](windows.md) and its original common
measure. Let $H=H_j$ be the resulting site indicator, with
$H_0=1$, and $0\le j\le M$ at fixed order. Take a fixed finite
roster of rows $r_i$ of $B,T,F=B-T$ or bounded combinations
as in [Original windows §1](../mass_gap_d01_localized_overlap_energy_20261229/windows.md).
Split by chirality first. Put $x_i=r_i/\sqrt q$, with
$q=a/\beta_N$. We allow any chiral row $w$ from this normalized
list. In particular, uniformly in the center $z$,
$$
       \sum_e |w(e)|^2 \max(a,\min(1,\operatorname{dist}(e,z)))^{-2}
                     \le P_N
$$
by [Hardy (3)](../overlap_d01_actual_Hardy_packets108_115_dec29/d01-actual-T-prefix-suffix-multiscale-Hardy-no-exp-full-depth-loss-dec29.md).
Use physical distances, sum over physical complex coordinates and
let $P$ denote the original nonnegative complete-pair coefficient
in [Collision §1](../mass_gap_d01_paired_cell_sampling_20261229/collision.md).
A chiral row in $P$ always brings its spin partner, with the
native orientation. For even $4\le d\le M$ write
$$
 T_d(H)=q^d\sum_{i,b,\mathbf e} H(b) P(b,x_i,\mathbf e).
$$
Here $b$ is one physical quaternion basis line of either chirality,
$H(b)$ acts at its site, and $\mathbf e$ consists of $d-2$
further unrestricted physical quaternion basis lines. Each pair
has two factors $\sqrt q$ accounted for by $q^d$. Then
$$
             [T_d(H_j)]\le P_N\,a^{b_0j-(d-2)-2\epsilon d},
             \qquad b_0=2+1/64.                                  \tag{1}
$$

Indeed, before spectral resolution, apply the weighted positive
quadratic form estimate [Collision (2)](../mass_gap_d01_paired_cell_sampling_20261229/collision.md)
to $\sqrt q\,w$. It is exactly the preceding spatial bound that
this step needs. The resulting physical summand keeps the square
of the clamped distance from the inserted coordinate to the
nearest other site. At fixed $b$ use the majorant in Windows §1
on its specified face set and apply the modified Tilt estimate.
There is no independent witness sum. In Collision (3) the $d-1$
ordinary vertices now form one block and the last vertex has
exponent $1-2\epsilon$. Hence at most
$\lfloor(d-1)/2\rfloor=d/2-1$ ordinary mutual pairs cost
$a^{-2}$ each, including coincidences. A mutual pair containing
the last vertex is summable since its exponent sum is
$4-4\epsilon$. This proves (1), also for $j=0$ with no tilt.
Only physical sources are integrated.

## 2. Weights at whole heights

Use the original matched line convention of
[Original windows §§2–3](../mass_gap_d01_localized_overlap_energy_20261229/windows.md).
At a positive height $0<c<1$ write $l_c$ for its quaternion
multiplicity in each chirality. A matched index specifies one
line in each sign. Let $k$ count all quaternion kernel lines.
As there, $k$ is even. For integers $0\le u_c\le l_c$ put
$$
 D(u)=k+2\sum_{c>0}u_c,\qquad
 M(u)=p_*q^k\prod_{c>0}s_c^{2u_c},\qquad
 s_c=q\sqrt{1-c^2}/c .
$$
Here $p_*$ is the native coefficient saturating the kernel with
no positive lines. Let $J(u)$ be the set of used positive
heights and include zero if $k>0$.

For each chiral quaternion line $g$ let
$h_g=\tfrac12\operatorname{Tr}(E_g H)$ and
$W_g=\sum_i\|x_i E_g\|^2$, where $E_g$ is the orthogonal
projection on its two complex directions. At each positive
height put
$$
\begin{aligned}
 h_c&=\tfrac12\operatorname{Tr}(E_c H),&
 A_{c,\sigma}&=\sum_i\|x_i E_{c,\sigma}\|^2,\\
 A_c&=A_{c,+}+A_{c,-},&
 X_c&=\min_\sigma A_{c,\sigma},\\
 B_c&=\min_{\sigma,\ g\subset E_{c,\sigma}}
                       (A_{c,\sigma}-W_g).
\end{aligned}
$$
A line in the minimum ranges over *all* quaternion lines in the
specified space. At zero put $h_0=\tfrac12\operatorname{Tr}(E_0 H)$,
$A_0=\sum_i\|x_i E_0\|^2$ and, for $k>0$,
$B_0=A_0-\max_g W_g$ over all chiral kernel lines in either
nonempty sign. These quantities are intrinsic. In particular
$0\le B_c\le X_c\le A_c$ for $c>0$ and $\sum_{c\ge0} A_c\le P_N$.
The letter $B$ with a height subscript denotes a scalar here.

Define the nonnegative weight
$$
 U(u)=K_0
 \prod_{u_c>0} X_c^{\,u_c-\delta_c} B_c^{\delta_c},
 \qquad
 \delta_c=\mathbf1_{\{u_c\ge2\}},\qquad
 K_0=\begin{cases}1&k=0,\\ A_0^{k-1} B_0&k>0.\end{cases}
$$
Zero powers have value one. We will use the simultaneous
pointwise inequality
$$
  \sum_{D(u)=d} M(u)U(u)\sum_{c\in J(u)}h_c
                        \le P_N\,T_d(H).                          \tag{2}
$$
No lower bound on any $A_c$ or on a gap between heights is used.

## 3. Two positive omissions

In $T_d$ leave $b,x_i$ unchanged and rotate **only** the $d-2$
unrestricted line sums into an orthonormal native frame, using
the invariance of the summed chiral symplectic form in
[Marginal §2](../mass_gap_d01_mixed_geometry_unbalanced_power_ultrasoft_dec29/d01-actual-strong-bare-flag-action-site-marginal-dec29.md).
Every term after rotation is still nonnegative. Consider a list
realizing $M(u)$ with all kernel lines and $u_c$ matched indices
at each positive height. Choose two **distinct matched indices**
and omit the line $g$ of sign $\sigma$ from the first and the
line $t$ of sign $-\sigma$ from the second. Keep all the other
$d-2$ lines exact. Use $b$ of sign $\sigma$ and $w=x_i$ of sign
$-\sigma$. The resulting term including $q^d$, before the site
weight, is exactly
$$
                M(u)\,\|b E_g\|^2\,\|w E_t\|^2 .                   \tag{3}
$$
In the positive mixed pairing the two remaining unmatched
partners have zero pairing with one another, even when the two
heights coincide. Each must take both its complex slots from the
one free line of opposite sign. All fully matched directions
are already occupied and the entire kernel is required. This
gives the two quaternion projection determinants in (3).
In particular no contraction of $b$ against $w$ can enter.

For a charged height $c\in J(u)$ positive and another used
positive height $c'\ne c$, take every possible $g$ at $c$ in
both signs and every $t$ at $c'$ in the opposite sign. For
each such choice complete the list in one way. Summing the
site basis with weight $H$ gives $h_g$ since $H$ commutes with
the spin partner. Summing $i$ gives $W_t$. Consequently these
terms cover $M(u)h_c X_{c'}$. If the only used positive height
is $c$ and $u_c\ge2$, use every $g$ and every opposite line
$t$ **except** the mate of $g$ in the frame at $c$.
The sum in the opposite sign then gives at least $B_c$ for
every $g$. Thus these terms cover $M(u)h_c B_c$.
In each case the remaining factors of $U(u)$ cost at most
$P_N$. For example if $u_{c'}\ge2$ there is still an $X_{c'}$
factor in $U(u)$ which can be reserved for the first case.

There is no multiplicity factor growing with the spectrum.
The remaining exact positive list records the two unmatched
partners. These determine both missing lines up to order.
Reinsertion determines the original occupancy, including within
ties. We sum over omitted lines in a fixed orthonormal frame
and use one completion for each choice, never all completions.
A fixed ordering and the choice of which hole has the site
weight cost at most a constant depending on $d$. The analogous
count with kernel holes below follows because their complement
in the compulsory kernel frame is uniquely known.

## 4. One positive and one kernel omission

Suppose $k>0$ and at least one positive height $c$ is used.
First charge the kernel. Omit a kernel line $z$ and one positive
line $t$ at $c$ of sign opposite to $z$. The free site pair of
the sign of $z$ must supply $z$, and the other free pair must
supply $t$ to its surviving mate. This gives (3) with $z,t$.
Every $z$ and every opposite $t$ can be used. Thus the terms
cover $M(u)h_0 X_c$, sufficient for $M(u)h_0 U(u)$.
This conclusion holds for the same weight $H$ whether or not
zero passes a selection test.

To charge a positive height the only remaining case after §3
has exactly one positive matched index, at $c$ with $u_c=1$.
Here $k=d-2\ge2$. Omit its line $g$ of either sign and a kernel
line $z$. Use $b$ in the sign of $g$ and $w$ in that of $z$.
For opposite signs the product in (3) is exact. For equal
signs the two free lines must jointly fill $g,z$. The coefficient
is $M(u)$ times the complex determinant of the quaternion matrix
$$
                  \begin{pmatrix}b_g&b_z\\w_g&w_z\end{pmatrix},
$$
where the entries are quaternion coordinates in the two omitted
lines, in frames with their spin partners. Indeed project to the
missing directions in the alternating four slots forced by the
kernel and the remaining positive mate. The fully occupied
terms contribute their original value. Normalize by the result
on the identity matrix. This determinant $\Delta$ is
nonnegative, and
$$
         |b_g|^2 |w_z|^2
            \le 2\Delta + 2|b_z|^2 |w_g|^2 .                      \tag{4}
$$
For $w_z\ne0$ eliminate $b_z$ by a quaternion row operation.
Then $\Delta=|b_g-b_z w_z^{-1}w_g|^2|w_z|^2$,
giving (4) by the triangle inequality and multiplicativity
of the norm. For $w_z=0$ the left side is zero.

Sum over all $g,z$, then $b,i$ as before. With $T(u)$ denoting
the sum of the particular nonnegative terms used for these
choices, we obtain
$$
            M(u)h_c A_0\le 2T(u)+2 M(u)h_0 A_c .
$$
Multiply by $X_c$. The last term is paid by the **kernel**
charge above times $2A_c$. Since
$U(u)=A_0^{k-1} B_0 X_c\le P_N A_0 X_c$ and all the extra
factors are polynomially bounded, this covers the positive
charge. The same physical summand can be used in a bounded
number of roles. The kernel hole and the single positive
unmatched mate are both visible in the remaining list.

## 5. Only the kernel

Now $d=k\ge4$. Diagonalize the compression of $H$ separately
on the two chiral kernel spaces in quaternion orthonormal
frames. This is possible by the spectral theorem, since the
site indicator commutes with the spin partner. Omit any two
distinct kernel lines $z,z'$. For opposite signs the pair of
their signs gives the product as before. For equal signs sum
the determinant of §4 over $b$ with weight $H(b)$. The result
for fixed $w$ is exactly
$$
                    h_z |w_{z'}|^2 + h_{z'} |w_z|^2 .
$$
Indeed the mixed scalar in the Schur expression is a real
part of a product against the weighted off-diagonal quaternion
entry of the compression. This entry vanishes, and the formula
extends to $w_{z'}=0$ by continuity. Thus up to a factor two
for ordering the terms cover
$$
          M(u)\sum_z h_z (A_0-W_z) \ \ge\ M(u) h_0 B_0 .
$$
This gives the required estimate for $K_0$ by the polynomial
bound on $A_0$. The two absent kernel directions are determined
by the remaining exact list, including if only one chirality
occurs. Together §§3–5 prove (2). The final intrinsic quantities
are measurable in the finite-dimensional spectral data, for
example the extrema are eigenvalue functions on each rank
stratum. The auxiliary resolving bases have disappeared.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
