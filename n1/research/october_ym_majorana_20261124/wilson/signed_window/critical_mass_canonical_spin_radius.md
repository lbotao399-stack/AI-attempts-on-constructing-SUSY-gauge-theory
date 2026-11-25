# Strictly positive Wilson source pressure at canonical weight one half

Let $p(h)$ be the limiting normalized logarithm per site of the complete canonical source norm in the [thermal Wilson pressure theorem](critical_mass_canonical_bulk_pressure.md), at any fixed $K>0$, $\beta=4\log N/K$, and any real $m_N\to0$. Write $h_{\rm sat}=\exp[-\tfrac14\int\log D(p)\,d^4p/(2\pi)^4]$ for its full-saturation radius, with the original Wilson squared symbol $D$. Then
$$
 p(h)\ge 6\log\frac{ h_{\rm sat}^2
                  \exp[\tfrac14\int\log D'(p)\,d^4p/(2\pi)^4]}{h},
 \qquad
 D'(p)=\Big(4-\sum_{\mu=0,1,2\;\mathrm{axes}}\cos p_\mu\Big)^2+
                 \sum_{\mu=0,1,2,3\;\mathrm{axes}}\sin^2p_\mu .
 \tag{1}
$$
In particular $p(1/2)>6\log(5001/5000)>0$. The left endpoint of the zero-pressure ray lies strictly between $5001/10000$ and $13/25$.

**A spin-coordinate minor.** In the [pinned original Majorana basis](../../../stage30_20261124/wilson/ward/verify_wilson_ward.py) the charge matrix pairs spin coordinates $1,4$ and $2,3$. Put $J=\operatorname{diag}(1,-1,-1,1)$ in this basis. It commutes with $C,\gamma_0,\gamma_1,\gamma_2$ and anticommutes with $\gamma_3$, directly by the displayed Pauli matrices in that source. Take even spatial side $N$ and retain the six spin–color coordinates at each site selected by $P=(1+(-1)^{x_3}J)/2$. This is an actual principal coordinate minor. All three colors of each selected spin are retained. Each site gauge rotation therefore acts within both the selected and omitted subspaces with determinant one. The modulus of this Pfaffian is constant on the full flat gauge orbit.

At flat links the scalar nearest-neighbor hop in direction 3 flips the sign of $(-1)^{x_3}J$, whereas all four Dirac sine hops preserve it; the direction-3 gamma flips $J$ as well. The scalar hops in the other three axes and the on-site term preserve it. Thus the compressed Wilson matrix is the restriction of the flat Wilson operator with just its direction-3 scalar cosine removed. Its squared singular-value matrix is the spin- and color-scalar Fourier multiplier $D'$ in (1), bounded below by one. The temporal spin seam is unchanged. The trace of $(-1)^{x_3}J\log D'$ vanishes by the spin trace; $\operatorname{Tr}P\log D'$ is one half the full trace. Since $C$ restricts unitarily to the retained space, the log of the principal Pfaffian modulus is $\tfrac14\operatorname{Tr}P\log D'$, namely $3V/2$ times the normalized thermal momentum average of $\log D'$. The omitted $6V$ coordinates cost $h^{-6V}$. Take the Riemann limit on even tori and subtract the signed pressure $3\int\log D$. The bulk theorem gives the same limit along every mass sequence and includes all other cutoff parities. This proves (1).

**Rational lower certificate.** For each of the first three momentum axes, put $c=\cos p_\mu$ and hold all other momenta fixed. Then $D'=a-bc$, with $b=8-2\sum_{\nu\ne\mu,\;\nu=0,1,2}\cos p_\nu\in[4,12]$ and $a-b\ge1$. The factor $\rho=a/b-\sqrt{(a/b)^2-1}$ lies in $[0,2/3]$. For the last axis $D'=A+(1-\cos(2p_3))/2$, $A\ge1$, and its corresponding $\rho\le3-\sqrt8<1/5$. With $n$ equally spaced midpoint angles on $[0,\pi]$, the excess of the discrete mean of $\log(a-b\cos p)$ over the continuous mean is $n^{-1}\log(1+\rho^{2n})$. For $\cos(2p_3)$ the excess is $2n^{-1}\log(1+\rho^n)$: the doubled midpoint angles are equally spaced across the full circle and their exponentials solve $z^n=-1$. Both formulas follow from factoring $a-b\cos p$ as a constant times $|1-\rho e^{ip}|^2$. Telescoping the four one-variable quadratures, the full midpoint excess is at most $3(2/3)^{2n}/n+2(1/5)^n/n<1/1600$ at $n=8$.

For the first three axes use $w_\mu=1-\cos p_\mu$. Then $A=1+4\sum_\mu w_\mu+2\sum_{\mu<\nu}w_\mu w_\nu$ over those three axes and their pairs. The [integer replay](verify_canonical_spin_radius.py) bounds each midpoint factor from below using outward dyadic cosine bounds. It verifies
$$
 (49729/100000)^8(1599/1600)
       \left(\prod_{\mathrm{midpoints}}D'(p)\right)^{1/8^4}>
                   (5001/10000)^4 .
$$
The saturated certificate gives $h_{\rm sat}>49729/100000$. The continuum-to-midpoint product correction is at least $e^{-1/1600}>1599/1600$. Together these inequalities give the stated strict bound.
