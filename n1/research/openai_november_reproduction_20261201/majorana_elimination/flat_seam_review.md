# Exact reversal of the three-spatial-seam Pfaffian comparison

Independent scope review by OpenAI Codex for Li Botao. Fix a cubic period $N\ge2$ and $m>-1$. Write $P_4(U),P_1(U)$ for the charge-normalized adjoint Wilson–Majorana Pfaffian on the same periodic fundamental links $U$, with antiperiodicity on all four axes or on time alone, respectively. The [massive-QCD stencil][donor] prescribes the former fermion seams. Its fundamental Dirac determinant on the adjoint image of the links is the square of the corresponding oriented Majorana factor. The positive Wilson action and the fundamental Haar prior of the present comparison are those of the $SU(2)$ regulator.

**Single spatial flip.** For one color in a real sign sector, a momentum $k$ contributes
$$
 f(k)=\left[m+\sum_{\mu\ {\rm lattice\ axes}}(1-\cos k_\mu)\right]^2+
       \sum_{\mu\ {\rm lattice\ axes}}\sin^2 k_\mu
$$
to the oriented Pfaffian. The four-spin determinant is $f(k)^2$. The positive choice of the full momentum product is fixed by continuation from large positive mass. In the flipped spatial axis $j$, write $b=m+1+\sum_{\mu\ne j,\ {\rm axes}}(1-\cos k_\mu)>0$, and let $s$ be the sum of $\sin^2 k_\mu$ on the other three axes. Then
$$
 f(k)=2b(z-\cos k_j),\qquad z=\frac{b^2+1+s}{2b},\qquad
 z-1=\frac{(b-1)^2+s}{2b}>0 .
$$
Indeed $s=0$ requires the antiperiodic temporal momentum to be $\pi$. This is possible only for odd $N$ and gives $b\ge3+m>2$. Every mode therefore stays nonzero throughout continuation down to the stated $m$.

For spatial seam bit $\eta=0,1$ let $k_j=(2\pi n+\pi\eta)/N$, $n=0,\ldots,N-1$. With $T_N$ the Chebyshev polynomial of the first kind,
$$
 \prod_{\substack{0\le n<N\\{\rm spatial\ modes\ in\ axis}\ j}}
 (z-\cos k_j)=2^{1-N}\,[T_N(z)-(-1)^\eta].
$$
To check multiplicities, put $z=(y+y^{-1})/2$, $y>1$. The factor $2y(z-\cos k_j)$ equals $(y-e^{ik_j})(y-e^{-ik_j})$. Both root sets solve $w^N=(-1)^\eta$, giving the square of $y^N-(-1)^\eta$. Hence switching one spatial seam multiplies the one-color Pfaffian at each transverse mode by $(T_N(z)+1)/(T_N(z)-1)>1$. The other two spatial seam bits are arbitrary. Let $r$ denote the resulting one-color ratio after all three switches. Then $r>1$.

**Two exact zero-action fields.** At identity links the three colors have the same momentum sectors, giving $P_4/P_1=r^3$. For the second field put the fundamental holonomy $\operatorname{diag}(i,-i)$ on every positive wrap link of each spatial axis, with all other links identity. All elementary plaquettes equal identity, since the wrap factors commute and cancel on opposite sides. Its adjoint action fixes the third color and multiplies the first two by $-1$ across each spatial wrap. Thus the neutral color contributes $r$ to the seam ratio, while each charged real color contributes $1/r$. With the same charge orientation,
$$
 \left.\frac{P_4}{P_1}\right|_{\rm identity}=r^3>1,\qquad
 \left.\frac{P_4}{P_1}\right|_{\rm toron}=r^{-1}<1 .
$$
For each fixed such $N,m$, continuity keeps the two strict signs on separate open link neighborhoods with both Pfaffians positive. At positive mass each neighborhood has positive probability under the original thermal law. These comparisons exclude a field-independent seam conversion and a definite pointwise ordering at zero action. The comparison of the integrated partition functions requires the full measure.

**Parity and overlap.** The same proof includes $m=-1$ because $1-\cos k_0>0$ at any allowed finite temporal momentum. For even $N$ the result holds for every real $m$: $\sin k_0\ne0$, $b<0$ gives $z<-1$ and $T_N(z)>1$ by evenness, while $b=0$ gives identical products in the flipped axis. Every switch therefore has ratio at least one, and the first switch has ratio strictly greater than one because a remaining periodic spatial momentum takes at least two different cosine values. At $N=2,m=-4$ the last switch has ratio exactly one. As direct rational checks, at $m=0$ the one-color ratios on $N=2,3$ are $2^{16}5^6/13^6$ and $29^8 43^8 53^{12}/(2^{28}11^{12}13^6 89^8)$, respectively. The earlier proof already gives the one-axis product at identity links on the project mass cap, and the general gap result bounds seam effects at commuting torons. The two examples here give the opposite strict inequalities for the full three-axis switch. [Existing one-axis product](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/static_spatial_transfer.md) · [Existing flat-toron gap estimate](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/spin_seam_spectrum.md)

[donor]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Lattice/Stencil.lean
