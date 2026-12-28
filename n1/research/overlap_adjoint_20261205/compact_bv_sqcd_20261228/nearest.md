# A certified two-site obstruction in the overlap Ward contact

There is an explicit nonzero coefficient already in one ternary side-three cell of the pure $SU(2)$ theory. The two sites are neighbors, and two of the three hits are on the **same** site with the same spin and different colors. This note proves the flat bound. The passage to the interacting normalized coefficient and locality at general widths are in [contacts](contacts.md).

Keep the spin matrices of [the donor replay](../check_ward_mass_response.py), numbered from zero for spin **components**. Number spacetime directions from one. Put $T_a=-i\sigma_a/2$ and $\mathcal X_{\nu a}(o)$ equal to the sum of the left derivative in $T_a$ at $(o,\nu)$ and the right derivative in $T_a$ at $(o-\nu,\nu)$. This is the derivative inside the brackets of [the gauge force (2)](../ward20_current_and_defect.md), blob `b329e53892664337843c780a5750c964309e57af`. It has no factor of one half. Use $\Gamma=\mathrm{chir}$, $C=-J\Gamma$ and the half-overlap of [regulator (2)](regulator.md).

## 1. Normalization and the component

In [Triple (2)](../overlap_ward_contact_triple_dec28.md) remove the **entire signed prefactor**, the counting row normalizations and the profile weights. Use mask and multiplier one and $e$ already in the $C^{-1}$ frame. On the flat infinite lattice take three odd inputs in this order, with $b$ the first unit displacement,

$$
\begin{array}{c|ccc}
 &\text{site}&\text{spin}&\text{color}\\ \hline
 1&0&0&1\\
 2&b&2&2\\
 3&b&2&3
\end{array}
$$

For output spin component **1** let $K_*$ be the coefficient of their ordered odd product in
$$
              \sum_{o,\nu,a}\gamma_\nu e^a(o)\,
                         e^T C(\mathcal X_{\nu a}(o)D)e .
$$
Only $o=0,b$ can occur. Then
$$
             \boxed{-0.273773<\operatorname{Re} K_*<-0.273751.}               \tag{1}
$$
Changing the order of the three odd sources changes this answer by the sign of the permutation. A minus on the original breaking and the sign of the equation are separate from (1).

The [earlier obstruction on PR 1070](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5d06dd7e63258df4cd525021572390098ae1f384/n1/research/overlap_adjoint_20261205/map134_scoped_research_snapshot_dec27/np-E08-unrestricted-deterministic-width-contact-obstruction-zero-total-hard-symbol-dec27.md), blob `7202a8d03f6581699ffea4ea824a6cca9ca5ecda`, proves existence of some finite displacement by a nonzero symbol at zero total momentum. Equation (1) localizes it and certifies its size without selecting an unknown Fourier coefficient.

## 2. A finite calculation with an analytic error bound

All integrals in momenta use normalized Lebesgue measure on $[-\pi,\pi]^4$. Write
$$
\begin{aligned}
 W(p)&=3-\sum_i\cos p_i,\quad
 H(p)=\Gamma\left(W(p)+i\sum_i\gamma_i\sin p_i\right),\\
 x^2=\omega(p)^2&=W(p)^2+\sum_i\sin^2 p_i
   =1+2\sum_{i<j}(1-\cos p_i)(1-\cos p_j),\\
 B_\nu(p,q)&=P_- e^{iq_\nu}+P_+e^{-ip_\nu},\qquad P_\pm=(\gamma_\nu\pm I)/2 .
\end{aligned}
$$
Here $P_-$ is a **negative** projector, and $1\le x\le7$. Set $y=\omega(q)$ in this note alone and $\widehat H=H/\omega$. The color-stripped adjacent derivative is
$$
 L_\nu(p,q)=
 (1+e^{i(p_\nu-q_\nu)})\,
 \frac{\Gamma\{\Gamma B_\nu-\widehat H(p)\Gamma B_\nu\widehat H(q)\}}
              {2(x+y)}.                                                       \tag{2}
$$
Indeed the variation of the Wilson forward hop gives $P_-$ and the backward one $P_+$. Translation of the insertion by $-\nu$ gives the second phase. For the spectral projections of $H(p),H(q)$ the divided difference of the sign is zero at equal signs and $2/(x+y)$ at opposite signs. This proves (2), including the half in $D$. At fixed $r,s$ take the kernel
$$
 L_\nu[r,s]=\int e^{ip\cdot r-iq\cdot s} L_\nu(p,q)\,dp\,dq .
$$

For any assignment $(i,j,k)$ of the three inputs the color factor of the differentiated matrix is $-\epsilon_{ijk}$. The exterior sign gives the same net minus for each assignment. The remaining spin-site kernel $CL_\nu$ is symmetric on exchanging its two indices, since $C\,\mathcal X D$ is skew and the color generator skew. Assignments with $i=1$ give zero in this output. The other four give the same value, and only $\nu=1,2$ contribute. Hence
$$
              K_*=-4\sum_{\nu=1}^2(\gamma_\nu)_{1,2}
                                    (C L_\nu[-b,0])_{0,2}.                    \tag{3}
$$
This argument does not replace the two equal-spin inputs by a squared Grassmann variable.

### Certified quadrature

Replace each of the eight integrals in (3) by the mean on the periodic grid of side $n=32$. This is only a quadrature of the infinite-lattice integral. Put $R=15/8$. On moving **one** variable into $|\operatorname{Im}p_i|\le\log R$ or the corresponding $q$ strip, the change in the Wilson matrix has norm at most $R-1$. The two complementary orthogonal projector directions in the hop give this bound. For real $t$, the unperturbed inverse of $H-it$ has norm at most $1/\sqrt{1+t^2}$. A Neumann series bounds the displaced inverse by $1/((2-R)\sqrt{1+t^2})$. Use the integral of the product of the two resolvents with $\Gamma B_\nu$ between them in the derivative of sign, with coefficient $-1/(2\pi)$ and left factor $\Gamma$. It agrees with (2) on the real axis before its adjacent factor. This gives an analytic extension without a square root branch choice. Only **one** resolvent is displaced. The Wilson tangent has norm $\le R$, the adjacent factor $\le1+R$ and the displacement phase $\le R$. Thus the full entry is bounded by
$$
                 A=\frac{(1+R)R^2}{2(2-R)}.
$$
The one-variable nonconstant alias sum is at most $2A/(R^n-1)$ by shifting the Fourier contours. Telescope the eight probability operations, with the other seven coordinates real. Counting the eight terms including multiplicity in (3), the error is at most $8\cdot8\cdot 2A/(R^n-1)$.

For this finite grid put $u(x)=(x-3)/(x+3)$, $f_j(x)=(1-u(x))u(x)^j$. In (2) use
$$
           \frac1{2(x+y)}=\frac1{12}\sum_{j\ge0}f_j(x)f_j(y).
$$
The first $m=12$ terms suffice. Since $|u|\le1/2$ and each $P_\pm$ has norm one, the tail per projector and placement is at most $2(3/2)^2(4/3)4^{-m}/12$. Sum over $4\cdot2\cdot4$ such terms in (3). These two errors are applied in this order.


### Reproduction with integers

For each retained $j$ the quadrature uses just
$$
\begin{aligned}
 F_j(r)&=\operatorname{avg}_p e^{ip\cdot r} f_j(x),\\
 A_j(r)&=\operatorname{avg}_p e^{ip\cdot r} f_j(x)\Gamma\widehat H(p).
\end{aligned}
$$
Expand the two phases times the two projectors. With starting pair $(r,s)=(-b,0)$ the four summands shift by
$$
   (0,-\nu,-),\quad(-\nu,0,+),\quad(\nu,0,-),\quad(0,\nu,+),
$$
where the last sign selects the projector. For the shifted pair $(r',s')$ use
$$
      \big(F_j(r')P_\pm F_j(-s')
             -A_j(r')\Gamma P_\pm\Gamma A_j(-s')\big)/12.
$$
Sign reversal of the momenta shows that $A_j$ is a real linear combination of $I,\gamma_i$. The scalar coefficient uses $W/x$. The coefficient of $\gamma_i$ uses $-\sin p_i\sin(p\cdot r')/x$. Average over sign flips and permutations of the four frequencies. For an orbit write $c_k=\sum_i\cos^k p_i$ and $S=4-c_2$. The only angular factors are

| Displacement type | Scalar | Unsigned sine factor for each nonzero axis |
|---|---|---|
| $0$ | $1$ | $0$ |
| $e_i$ | $c_1/4$ | $S/4$ |
| $2e_i$ | $c_2/2-1$ | $(c_1-c_3)/2$ |
| $e_i+e_j,\ i\ne j$ | $(c_1^2-c_2)/12$ | $(S c_1-c_1+c_3)/12$ |

The individual displacement signs multiply the corresponding sine factors. The table follows by averaging the diagonal and distinct-index sums. For example $\sum_{i\ne j}\sin^2(p_i)\cos(p_j)=Sc_1-c_1+c_3$. The multiplicity is the number of distinct permutations times two for each frequency off $0,\pi$.

Run `python3 -I -B -W error check_contacts.py`. Its function `certificate` encloses all these sums with integer endpoints in units $2^{-60}$, using the cosine half-angle recursion with integer square root and outward rounding. It computes the real projector multipliers times two as exact integers in the donor basis. After adding the rational error bounds above the outer endpoints, rounded out to six decimal places, give (1). Floating point is used only for the display and a separate numerical test.

The other two checks have different purposes. One computes the six assignments at momenta $\pi/2$ times $(1,0,0,0),(0,1,0,0),(-1,-1,0,0)$ with the spins in section 1, giving $(0,1-i/\sqrt3,-2i+2i/\sqrt3,0)$ as in PR 1070. The last differentiates the full signed polar matrix at a flat $2^4$ lattice by a centered numerical difference. It compares all spin-site blocks with the antiperiodic transform of (2) in the negative adjoint color entry, including each incoming link across the spin cut. Neither supplementary check is needed for the interval proof.
