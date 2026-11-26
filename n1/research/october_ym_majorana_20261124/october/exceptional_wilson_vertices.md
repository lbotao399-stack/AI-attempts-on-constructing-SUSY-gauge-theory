# Exact Wilson vertices at the exceptional grid points

Fix a simple October gauge group with adjoint Casimir $C_A$, a bare Wilson family satisfying the source's grey and analytic fee hypotheses, and a transverse background of unit color $B$ along direction 1. For external momentum $p=t e_0$, put $z=e^{it}$ and $d=2-z-z^{-1}=4\sin^2(t/2)$. The links use the submitted order $\exp(\mathrm{quantum})\exp(\mathrm{background})$. The two routed quantum momenta in the cubic Wilson vertex are $-(k+p)$ and $k$. At $k=0,-p$ the regulated ghost one-leg correction vanishes identically since the transverse sine vanishes. The vector regulator is the same correction on each axis. [Wilson chart and stencil](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/STATIONARY/OneLoop/WilsonVertices.lean#L132-L190) · [Real source vertex](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/STATIONARY/OneLoop/WilsonVertices.lean#L233-L236) · [Regulator entries](OctoberBareVectorRegulator.lean)

**Vector bubble.** At $k=0$, write $X,Y$ for the outgoing and incoming quantum color slots, respectively. Factor out $\langle X,[B,Y]\rangle$ from the vertex. On an oriented $(i,j)$ square the four ordered edges are $(i,0,+),(j,e_i,+),(i,e_j,-),(j,0,-)$, with the middle entry the displacement. A leg of momentum $w e_0$ on a link at displacement $e_\ell$ picks up $e^{iw\delta_{\ell0}}$. For the eight ordered exponent arguments $L_\ell$, the plaquette logarithm through degree two is

$$
\sum_{\substack{\ell=1,\ldots,8\\\mathrm{ordered\ factors}}}L_\ell
+\frac12\sum_{\substack{1\le\ell<m\le8\\\mathrm{ordered\ factor\ pairs}}}[L_\ell,L_m].
$$

The linear plaquette curl of the zero-momentum quantum leg is zero. Thus the cubic derivative of the scalar price drops out. Its first derivative is zero, and its Hessian is the color inner product. Pairing the linear and quadratic terms gives the cubic Wilson vertex. The submitted gauge-fixing term at $k=0$ has only its $(0,1)$ entry, equal to $-(z-1)$. Enumerating the four edges gives the following entries on axes $0,1$. All entries involving axes 2 and 3 vanish. [Price jet](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/STATIONARY/OneLoop/WilsonVertices.lean#L166-L184) · [Gauge-fixing vertex](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/STATIONARY/OneLoop/Leading.lean#L93-L105)

| Axis entry | Wilson | Gauge fixing | Total |
|---|---:|---:|---:|
| $(0,0)$ | $0$ | $0$ | $0$ |
| $(0,1)$ | $-(z-1)$ | $-(z-1)$ | $-2(z-1)$ |
| $(1,0)$ | $z-z^{-1}$ | $0$ | $z-z^{-1}$ |
| $(1,1)$ | $-d/2$ | $0$ | $-d/2$ |

Write $V(z)$ for the total column's matrix. Exchanging the quantum legs transposes the axis matrix and negates the extracted color tensor. At $k=0$ the returning vertex is $-V(z^{-1})^{\mathsf T}$. The other exceptional routing interchanges $z$ and $z^{-1}$. Since $|z|=1$ and the color trace is $-C_A$, both numerators are

$$
C_A\left(4|z-1|^2+|z-z^{-1}|^2+\frac{d^2}{4}\right)
= C_A\left(4d+4d-d^2+\frac{d^2}{4}\right)
= C_A d(8-3d/4).
$$

The $k=0$ vacuum denominator is $\mu^2$. The other is $\mathrm{throne}(\mu,p)=d+\mu^{20}(d+\mu^2)^{-9}$. Hence each exceptional raw bubble is exactly

$$
\frac{C_A}{\mu^2}\,
\frac{d(8-3d/4)}{d+\mu^{20}(d+\mu^2)^{-9}} .
$$

At $t=0$ the $k=0$ bubble is zero. Taking the ordinary second $t$-derivative there gives $16C_A/\mu^4$. [Regulated vacuum propagators](OctoberBareComplex.lean) · [Color trace](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/STATIONARY/OneLoop/Bubbles.lean#L14-L27)

**Vector tadpole.** The diagonal quantum trace at $k=0$ differentiates twice in a constant quantum link $U_j=\exp(vX)$ along a single direction $j$, with the other links equal to the identity. This link configuration is flat for every $v$. The second derivative in the background waves of momenta $p,-p$ therefore uses only the Hessian of the price at the identity. For each plaquette containing direction 1, let $i\ne1$ be its other direction. Differentiating the two background links around that plaquette and using invariance of the inner product gives

$$
\left\|\bigl(e^{it\delta_{i0}}\operatorname{Ad}(U_i)-1\bigr)B\right\|^2
=2-2\cos(t\delta_{i0})\,
\langle B,\operatorname{Ad}(U_i)B\rangle .
$$

Here the Hermitian norm pairs the opposite Fourier modes. The common orthogonal factor $\operatorname{Ad}(U_1)$ and the orientation sign cancel in the squared norm. Only $j=i$ contributes to the two $v$ derivatives. The sum over an orthonormal color basis of $\|[X,B]\|^2$ is $C_A$. The resulting Wilson arch trace is $C_A(2\cos t+4)$. At every source grid momentum, the identity between these plaquette derivatives per unit volume and the bare arch follows from the four-leg part of $\mathrm{grey}$ and $\mathrm{drinkLocate}$. Continuity on the real section extends it from the union of grids. [Source identification and normalization](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/STATIONARY/OneLoop/Lattice.lean#L100-L114) · [Bare-family hypotheses](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/STATIONARY/OneLoop/Lattice.lean#L476-L497)

In the gauge-fixing arch the two vacuum $\mathrm{matina.tab}(0)$ factors occurring in the separate direct terms vanish. Each surviving product of one-leg insertions has phase $e^{\pm ip_1}=1$. The scalar regulator arch is constant in $t$ on this line, and the vector regulator arch has four copies of its trace. The full tadpole trace at $k=0$ thus differs from $C_A(2\cos t+4)/\mu^2$ by a $t$-independent term. Its ordinary second derivative and measured second difference are

$$
T_v(\mu,0)=-\frac{2C_A}{\mu^2},\qquad
\frac{2C_A}{\mu^2 h^2}\bigl(\cos(2h)-2\cos h+1\bigr),
\qquad h=2\pi/n .
$$

[Single gauge-fixing insertion](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/STATIONARY/OneLoop/Leading.lean#L47-L57) · [Regulator tadpole](OctoberBareRegulatorTadpoleTrace.lean) · [Four-axis regulator trace](OctoberBareVectorRegulator.lean)

**Exceptional contribution to the measured difference.** Write $d_j=4\sin^2(jh/2)$ and $R_j=d_j(8-3d_j/4)/(d_j+\mu^{20}(d_j+\mu^2)^{-9})$ for $j=1,2$. For $n\ge4$ both exceptional routings are distinct at each nonzero measured momentum. The sum of the two vector-bubble routings and the zero-internal-momentum vector tadpole, with the source weights $-1/4$ and $1/4$, is

$$
\frac{C_A}{n^4\mu^2h^2}
\left(R_1-\tfrac12 R_2+\tfrac14(2d_1-d_2)\right).
$$

At fixed $n$ the bracket tends as $\mu\downarrow0$ to $4+d_1(2-d_1)/8$, using $d_2=4d_1-d_1^2$. In a joint limit $n\to\infty$, $\mu/h\to0$, the bracket tends to $4$. Multiplication of the displayed expression by $(n\mu)^2$ gives the limit $C_A/\pi^2$. The replay expands all four routed vertices by the plaquette logarithm and independently multiplies the ordered $SU(2)$ plaquette matrices for 64 cubic and 12 quartic entries. [Exact replay](check_exceptional_plaquette.py)

For the corresponding [full measured crossover](measured_fourier_crossover.md), $\mathrm{transverse\_mode\_grid}$ applies to $j=0,1,2$ when $n\ge4$ and $\mathrm{bare\_wilson\_awards}$ supplies the same fixed bare kernel for every matched path. On $r>8\rho$, each scaled derivative of the inverse, one-leg and two-leg factors through order three has respective size $Cs^{-2},Cs,C$. The Leibniz rule thus gives $Cs^{-5}$ for the third derivative of each traced product. In the remaining ball for $\mu<h$, every required nonzero endpoint has $2h/\pi\le(\mathrm{stone}+\mu^2)^{1/2}\le\sqrt{101}\,h$. A shifted zero in a tadpole at $k\ne0$ sets both ordered numerators to zero because $k_1=0$. The only unbounded sampled contributions on that ball are exactly the terms displayed above. [Finite-mode identity and path match](OctoberWilsonGrid.lean#L14-L51) · [Ordered scalar insertions](OctoberBareTadpoleInsertions.lean)
