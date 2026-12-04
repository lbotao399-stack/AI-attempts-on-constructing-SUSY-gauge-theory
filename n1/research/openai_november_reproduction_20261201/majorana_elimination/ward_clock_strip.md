# The signed Ward mass from the first half of the thermal circle

Wilson–Majorana B08.3.3, [issue 107][issue], input [bbd6eed0][input]. The November QCD [Calibration.Transported][qcd] carries the physical mark with the density. The November chiral [paid][su5] reads the mark with its nonzero partition. Use the [original independent pair of marked Majorana histories][pair], its signed partition $Z_N$, and the [raw readings and early norm $D$][previous]. At clock $t=N/3$, $Z_Y=P/Z_N^2$ is the signed numerator, $Z_X=\widehat\delta/Z_N^2$ the denominator, and $Z_1=W$ the strictly positive full-source Wronskian.

## A bound from earlier and later first-half readings

Let $p=l_0+1$, where $l_0$ is the fixed disjoint early cut in $D$. For $F=1,X,Y$, or $Y-m_*X$ with bounded trial mass $m_*$, the raw pair sum extends holomorphically to $p<\operatorname{Re}s<N-p$ with
$$
 |Z_F(s)|\le16(1+|m_*|)D^2 .
$$
Use $m_*=0$ for the first three cases. In the pair expansion the factor $s_i-s_j$ cancels the secant divisor. With gap $v=E_i-E_j>0$, the remaining thermal sine has modulus at most $\exp(|N/2-\operatorname{Re}s|v)$. Each factor $|\sinh E_i|$ is at most $e^{|E_i|}$ and $A_i|d_i|\le(A_i+\|e_i\|^2)/2$. Since $v\le |E_i|+|E_j|$ and $|N/2-\operatorname{Re}s|+1\le N/2-l_0$, the two early and reflected weights in $D^2$ dominate the absolute pair series uniformly. This proves holomorphy by locally uniform convergence and covers the midpoint where all raw readings vanish.

Set $L=N-2p$, $\theta=\pi/(2L)$, $M=\lfloor L/2\rfloor$, and $n_0=t-p$. The sampled clocks are $p+n$, $1\le n\le M$, $n\ne n_0$. The midpoint can be filled by its exact zero when $N$ is even. Put
$$
 z_n=\frac{\sin[\theta(n-n_0)]}{\sin[\theta(n+n_0)]},\qquad
 B_n=\prod_{\substack{1\le m\le M,\ m\ne n\\\mathrm{clock\ nodes}}}
       \frac{|\sin[\theta(n-m)]|}{\sin[\theta(n+m)]}.
$$
The estimate with $n_0$ omitted obeys
$$
 \left| Z_F(t)-
 \sum_{\substack{1\le n\le M,\ n\ne n_0\\\mathrm{clock\ nodes}}}
 (-1)^{|n-n_0|+1}(1-z_n^2)\frac{B_{n_0}}{B_n} Z_F(p+n)\right|
 \le16(1+|m_*|)D^2 B_{n_0}.                                      \tag{1}
$$

Indeed $z(s)=\sin[\theta(s-t)]/\sin[\theta(s+t-2p)]$ maps the strip to the unit disk, taking $t$ to zero. This follows by first mapping to the upper half-plane by $\exp[i\pi(s-p)/L]$ and then sending the image of $t$ to zero. The disk distances $|(z_n-z_m)/(1-z_n z_m)|$ are the factors of $B_n$. For the finite product $B(z)=\prod_{n\ne n_0}(z-z_n)/(1-z_nz)$, apply the residue formula to $Z_F(s(z))/(zB(z))$ on circles tending to the unit circle. There $|B|\to1$ uniformly. The coefficient of each reading is $-B(0)/(z_n B'(z_n))$ and the boundary remainder is bounded by $|B(0)|$ times the strip bound. The real nodes are strictly increasing, giving the alternating signs in (1).

At fixed $p$, the absolute sum of the coefficients in (1) is $O_p(\sqrt t)$. To see this set $Q_n=B_n/\sin(2\theta n)$. Cancellation of consecutive sine products gives
$$
 \frac{Q_{n+1}}{Q_n}=
 \frac{\sin^2[\theta(n+1/2)]-\sin^2(\theta/2)}
      {\sin^2[\theta(M+1/2)]-\sin^2[\theta(n+1/2)]}.
$$
The ratio crosses one at $n=L/3+O(1)=n_0+O_p(1)$, by $\sin^2(\pi/6)=1/4$ and $\sin^2(\pi/4)=1/2$. The derivative of its logarithm, treating $n$ as real, is at least $2\theta\cot[\theta(n+1/2)]\ge2\theta$ for $1\le n\le M-1$. Within bounded distance of the crossing it is also $O(1/L)$. Summing the logarithms gives $Q_{n_0}/Q_n\le C_p\exp[-c(n-n_0)^2/L]$. For $n\ge n_0/2$ the remaining ratio $\sin(2\theta n_0)/\sin(2\theta n)$ is bounded, and for $n<n_0/2$ its $O(L)$ upper bound is absorbed by the Gaussian. This proves the claimed sum and gives the propagated enclosure for noisy neighboring readings.

The product in (1) has the exact exponential rate
$$
 \lim_{N\to\infty}\frac{\log B_{n_0}}t
 =\int_0^{3/2}
 \log\frac{|\sin[\pi(1-y)/6]|}{\sin[\pi(1+y)/6]}\,dy
 =-\frac{15}{2\pi}\operatorname{Cl}_2(\pi/3).                       \tag{2}
$$
Here $\operatorname{Cl}_2(u)=\sum_{k\ge1\;\mathrm{Fourier\ modes}}\sin(ku)/k^2$. At the omitted node, the Riemann sum of the logarithmic singularity converges by splitting off $\log(|n-n_0|/t)$ and applying the factorial formula to the two sides separately. Integrating $\log(2\sin u)$ gives $-\operatorname{Cl}_2(2u)/2$ from zero to $u$. The identity $\operatorname{Cl}_2(u)-\operatorname{Cl}_2(\pi-u)=\operatorname{Cl}_2(2u)/2$ then gives (2).

This rate is less than $-\log 11$. The [interval replay][check] bounds the Fourier tail after 1,000 terms by $1/1000$. Thus in the [two-short-clock bound][previous], $U(j)=W(j)/(N/2-j)$, it suffices that $t^{-1}\log[W(j)/D^2]\to0$ and $\liminf U(j+d)/U(j)\ge 11^{-d}$ at fixed disjoint $j$ and fixed positive integer $d$. Under these hypotheses (1) has a strictly negative upper error rate also in $W(t)$ units. At $m=-1/2592$ the signed law on the prescribed coupling trajectory still requires these inputs and a negative margin for the reconstructed numerator.

## Sharp interval from earlier clocks

The original spectral pair formula also gives $Z_F(N-s)=-Z_F(s)$ throughout the strip, since every clock factor is $\sinh[(N/2-s)(E_i-E_j)]$. Set $w(s)=\tan[\pi(s-N/2)/(2L)]$, mapping the strip to the disk with $w(N-s)=-w(s)$. Divide the raw function by its strip bound $16(1+|m_*|)D^2$. Its disk representative is odd, real on the real diameter and bounded by one. Schwarz's lemma and its Taylor expansion give the exact parametrization $w h(w^2)$ with $|h|\le1$. Conversely every such real disk function $h$ gives an admissible odd analytic function for this norm test.

At an earlier clock $p+n$ let $u=w(p+n)^2$ and let $a$ be the divided reading there divided once more by $w(p+n)$. For $|a|<1$, one Schur step replaces every subsequent datum $(z,b)$ by
$$
 \left(z,\ \frac{b-a}{1-ab}\,\frac{1-uz}{z-u}\right).                 \tag{4}
$$
The disk automorphism taking $a$ to zero gives a bounded analytic function vanishing at $u$; dividing out $(z-u)/(1-uz)$ preserves the unit bound by Schwarz's lemma. The inverse step sends a remaining target value $v$ at $z=w(t)^2$ to $(a+qv)/(1+aqv)$, $q=(z-u)/(1-uz)$. Start the reverse recursion with $[-1,1]$, swap endpoints whenever $q<0$, and multiply the final interval by $16(1+|m_*|)D^2w(t)$. Every point of the interval is attained in the odd strip class, by a constant for the final disk function followed by the inverse steps. If $|a|=1$, the maximum principle forces the remaining function to be constant. Inconsistent readings fail the disk test. This gives a necessary interval for the actual signed numerator with the original physical normalization.

For zero data at successive nodes $1\le n\le R<n_0$, the half-width in units of the strip bound is exactly
$$
 |w(t)|\prod_{\substack{1\le n\le R\\\mathrm{earlier\ clocks}}}
    \frac{\tan[\theta(n_0-n)]}{\tan[\theta(n_0+n)]}.                   \tag{5}
$$
Indeed at zero each inverse step multiplies by $q$. Its modulus is the product of the two disk distances from the clock and its reflection, yielding the tangent ratio. Half the difference of two admissible functions agreeing at the earlier clocks has unit bound and those zeros. Thus (5) also bounds the half-width for arbitrary exact data. Zero data attain that bound.

For $R=o(t)$ Taylor expansion of $\log\tan(\pi x/2)$ about $x=n_0/L$ gives the logarithm of the product in (5) as
$$
 -\frac{\pi R(R+1)}{L\sin(\pi n_0/L)}
       +O_p(R^4/L^3).
$$
The derivative is $\pi/\sin(\pi x)$ and the third derivative is bounded on a fixed neighborhood of $1/3$. At $R/\sqrt t\to b<\infty$ the worst half-width tends to $(2-\sqrt3)\exp[-2\pi b^2/(3\sqrt3)]$. For $R/\sqrt t\to\infty$ and $R=o(t)$ it tends to zero.

For $R=n_0-2$ the last centered reading uses one-history data only through $t-1$. The logarithmic rate of (5) per $t$ is
$$
 \int_0^1\log\frac{\tan[\pi(1-y)/6]}{\tan[\pi(1+y)/6]}\,dy
 =-\frac{5}{\pi}\operatorname{Cl}_2(\pi/3)<-\log5.                     \tag{6}
$$
Removing the endpoint logarithm uses the same factorial estimate as in (2); omitting the final neighbor costs $O(\log t)$ in the log product. For the integral, the primitive from zero to $u$ of $\log\tan x$ is $-[\operatorname{Cl}_2(2u)+\operatorname{Cl}_2(\pi-2u)]/2$. Its values at $\pi/6$ and $\pi/3$ agree and $\operatorname{Cl}_2(2\pi/3)=2\operatorname{Cl}_2(\pi/3)/3$. The rational Fourier-tail estimate used for (2) certifies the strict inequality. The [two-short-clock lower bound][previous] therefore gives exponentially vanishing width in $W(t)$ units if $t^{-1}\log[W(j)/D^2]\to0$ and $\liminf U(j+d)/U(j)\ge5^{-d}$ for one fixed disjoint $j$ and positive integer $d$. The error from uncertain input readings must be propagated separately through (4).

## The fixed-negative ordered limit

Take the compact weak-coupling limit at fixed period, then $N\to\infty$ at fixed $j$, and only then $j\to\infty$. Use $b=1+m=2591/2592$ at zero momentum and $M_f=-\log b$ for its gluino energy. In this paragraph the one-history rows are in $g^2$ units and their products in $g^4$ units, after signed vacuum normalization. At fixed $j$ the compact harmonic zero mode is $O(N^{-4})$. For nonzero spatial momentum $k$, $N\omega_b\ge c>0$ bounds the photon image denominator, and $\omega_f\ge M_f$ by the [Wilson dispersion estimate][free]. The electric and magnetic clover strengths in [the compact finite sum (7), (11)–(14)][compact] are $O(|k|^2)$ and their ratios to $|k|^2$ both tend to $2$. The integrands are bounded by $C_b|k|$ near zero. This gives the spatial Brillouin integral after $N\to\infty$.

Next $(\omega_b+\omega_f-M_f)/|k|\to1$. The Wilson spin factor tends to $-1$ and the mixed factor $\sinh\omega_b/\sinh\omega_f$ tends to zero. The scaling $k=u/j$ is dominated by a polynomial times $e^{-c|u|}$ because $\omega_b\ge c|k|$. Each leading plane contributes
$$
 \frac{6}{2\pi^2 b}\int_0^\infty u^3 e^{-u}\,du=\frac{18}{\pi^2 b}.
$$
In the compact donor notation the limits of $j^4e^{M_fj}(c_1,c_2,T_1,T_2,S_1,S_2)$ are $(0,2,1,1,0,-2)$ times this coefficient. The centered difference multiplies each limiting entry by $-\sinh M_f$, by applying the same estimate at $j\pm1$. Consequently
$$
 \lim_{j\to\infty}j^8e^{2M_fj}
 (W,\widehat\delta/Z_N^2,P/Z_N^2)_{\rm ordered}
 =\left(\frac{18}{\pi^2 b}\right)^2
 (4\sinh M_f,\,2\sinh M_f,\,-2\sinh^2 M_f).                        \tag{3}
$$
The early $D/g^2$ has a finite positive limit by the same fixed-clock integrals for full and electric diagonals. Positivity follows from the full squared spin norms on small nonzero momenta. For sufficiently large fixed $j$, $W(j)/D^2$ therefore has positive finite ordered limit. The ordered ratio $U(j+d)/U(j)$ tends to $e^{-2M_fd}=(2591/2592)^{2d}$ as $j\to\infty$. The factor $(N/2-j)/(N/2-j-d)$ tends to one at fixed $j,d$. This verifies both short-clock inputs with the original compact holonomy term in the stated order of limits. The available fixed-period continuity radius has no lower bound at $g^2=1/\log N$.

At $N=60$, $t=20$, $l_0=3$, the interval replay includes all $60^3$ spatial modes, the compact zero mode and both thermal images. In the same ordered units $D/g^2<8451/10^6$, $B_{16}<6724/10^{20}$ and the absolute coefficient sum is below $29/5$. The inferred numerator divided by $Z_N^2g^4$ is in $[-256096,-256095]/10^{21}$. The right side of (1) is less than $77/10^{21}$. Thus the neighboring readings certify the negative sign without the central signed reading. Evaluating it separately gives an interpolation residual smaller than $1588/10^{28}$. Strictness and fixed-period continuity give the sign certificate also on the original compact theory at this period for all sufficiently small positive couplings.

At $N=90$ in the same compact ordered reference, (4) applied to the numerator at clocks $5$ through $28$ puts $P(30)/(Z_N^2g^4)$ in $[-8222,-6850]/10^{21}$. The centered differences use one-history rows only through clock $29$. Direct evaluation at $30$ lies inside this interval. At $N=84$ the corresponding interval from clocks $5$ through $26$ contains zero, although direct evaluation at $28$ is negative. Both tests use all spatial modes, the compact zero mode and both temporal images.

For a sufficient finite-error test on the **actual** period $90$ use the residue coefficients of (1) on the disk function $h$ in (4). In the target-centered disk the nodes are $v_n=(w(p+n)^2-w(t)^2)/(1-w(p+n)^2w(t)^2)$. Write $B$ for their Blaschke product and multiply each residue coefficient $-B(0)/(v_nB'(v_n))$ by $w(t)/w(p+n)$ to return to the raw readings. The absolute coefficient sum is less than $19205$. In $g^4$ units the compact linear estimate is below $-7536/10^{21}$ and its strip remainder is below $685/10^{21}$. Hence the physical numerator is negative at $t=30$ if the physical $D/g^2$ is at most twice its compact value and each of the 24 physical readings $P(j)/(Z_N^2g^4)$ differs from its compact value by at most $2/10^{22}$. The resulting upper endpoint is less than
$$
 (-7536+4\cdot685)/10^{21}+19205\cdot2/10^{22}
 =-955/10^{21}.
$$
These two interacting input bounds remain open.

## A relative test on the original one-history currents

At $N=90$, $m=-1/2592$, take the early norm $D$ at $l_0=11$. Divide each physical, signed-vacuum-normalized derivative $\partial T_1,\partial T_2,\partial S_1,\partial S_2$ by its common $D$. For the compact reference divide each derivative by the compact value of the same $D$ in the same units. At each separation in
$$
 13,\ 14,\ 16,\ 17,\ 19,\ 22,\ 25,\ 27,\ 28
$$
suppose each physical normalized derivative differs from its compact counterpart by at most $1/50$ times the absolute value of that counterpart. Then
$$
 \frac{P(30)}{Z_N^2D^2}<-\frac{17}{10^{11}} .
$$
All required undifferentiated input rows occur at separations at most $29$. The interacting relative-error hypothesis is open.

Indeed the [signed midpoint Gram formula][pair] gives the even spin sum for $T_1,S_1$ and the odd spin difference for $T_2,S_2$. The respective midpoint marks are $\operatorname{Re}\langle u_i,e_i\rangle$ for $T$ and $\|u_i\|^2-2\operatorname{Re}\langle u_i,e_i\rangle$ for $S$. Their absolute values are bounded by $1/2$ and $13/8$, respectively, times $\|u_i\|^2+\|e_i\|^2$. For the second bound use $(13/8-1)(13/8)=65/64>1$ and Cauchy–Schwarz.

For a transition with signed energy $E_i$ put $q=e^{-|E_i|}$. Dividing its centered derivative by its early thermal factor $2\cosh[(45-11)E_i]$ leaves, up to a sign independent of the clock $j$,
$$
 \frac{(1-q^2)\left(q^{j-12}\mathbin{\pm}q^{78-j}\right)}
      {2(1+q^{68})}.
$$
The minus sign applies to $T_1,S_1$ and the plus sign to $T_2,S_2$. At $E_i=0$ both derivatives vanish. The positive early weights in $D$ therefore bound the normalized error of any real linear combination by the corresponding mark constant times the supremum of its scalar kernel.

Use the following integer coefficients in the order of the nine listed separations, all divided by $10^7$,
$$
 (214,-3587,152561,-511283,1387462,-5625656,26651668,-74683854,62632561).
$$
Subtract their kernel combination from the kernel at $30$. Since $1+q^{68}\ge1$, bound the residual polynomial after removing the denominator factor $1+q^{68}$. For its coefficient $a_i$ of $q^i$, its degree-68 Bernstein coefficient at $k$ is
$$
 \sum_{\substack{0\le i\le k\\\mathrm{monomial\ degrees}}}
     a_i\binom{k}{i}\big/\binom{68}{i}.
$$
Four midpoint subdivisions give 16 intervals. On each, the Bernstein basis is nonnegative and sums to one. The [rational replay][current-slope] bounds the absolute coefficients on all intervals by $13608/10^9$ for the minus sign and $939/10^9$ for the plus sign. For each compact slope, multiply the absolute value at each clock by the absolute coefficient there and sum. One fiftieth of this sum, plus the certified kernel error times its mark constant, bounds the error of the physical normalized slope around the compact linear combination. Interval endpoint products in the original order $\partial T_1\partial S_2-\partial T_2\partial S_1$ give the displayed strict bound.

## One earlier clock for all sufficiently large periods

Fix $m=-1/2592$, $t=N/3$, $b=2591/2592$ and the compact zero-momentum gluino energy $M=-\log b$. Take $D$ at $l_0=t-4096$. At $j=t-64$ compare the four physical slopes $\partial T_1,\partial T_2,\partial S_1,\partial S_2$ divided by their common $D$ to the corresponding compact slopes divided by the compact $D$. If eventually each discrepancy is at most one tenth the absolute value of the corresponding compact ratio, then
$$
 \limsup_{\substack{N\to\infty,\ 3\mid N\\\mathrm{cubic\ tori}}}
 \frac{P(t)}{Z_N^2D^2\sinh^2(M)b^{8064}}\le-\frac{653}{40000}.
$$
The comparison uses one disjoint centered stencil, ending at $t-63$. It remains open for the prescribed interacting trajectory.

To transport that stencil, write $x=|E_i|$ for the absolute signed transition energy. After division by the early weight $2\cosh[(N/2-l_0)E_i]$, the absolute change of the slope kernel from $j$ to $t$ is at most
$$
 \sinh x\,(1-e^{-64x})
 \left(e^{-4032x}+e^{-(N-t-l_0)x}\right).
$$
This follows by subtracting the two forward powers and the two reflected powers separately. Their common denominator $1+e^{-(N-2l_0)x}$ is at least one. Use $\sinh x\le xe^x$, $1-e^{-64x}\le64x$ and $\sup_{x\ge0} x^2e^{-a x}=4/(e^2a^2)$ for $a>0$. Multiplying by the two mark constants gives an upper limit for the discrepancy of normalized slopes at the two clocks of $128/(e^2\,4031^2)$ for $T$ and $416/(e^2\,4031^2)$ for $S$, since $N-t-l_0\to\infty$. The exact inequalities
$$
 \sinh(M)b^{4032}=\frac{b^{-1}-b}{2}b^{4032}>\frac1{12500},
 \qquad e^2>7
$$
put these discrepancies below $\sinh(M)b^{4032}/64$ and $\sinh(M)b^{4032}/20$, respectively.

For the compact comparison use the [full finite sum][compact], including its spatial zero mode. At either fixed offset from $t$, multiply the undifferentiated electric and magnetic diagonal sums by $N^4e^{M(t-\mathrm{offset})}$ in the compact $g^2$ units. The two limits are positive. Every nonzero fixed spatial Fourier mode has equal leading electric and magnetic strengths, since each divided by $|k|^2$ tends to $2$. The two photon images have the same weights in the two diagonals. In (11) of the source $a\to-1$, $r\to0$ and the reverse gluino is exponentially suppressed. The centered derivative on either photon arc tends to the multiplier $-\sinh M$. The change of the fixed offset affects neither limiting sum. Dominated convergence follows from the [dispersion and summable majorant][free] $C(1+|n|)e^{-c|n|}$ for nonzero spatial Fourier labels $n$; any fixed shift of the clock preserves a summable bound for all sufficiently large $N$. The compact spatial zero mode in (12) contributes electric and magnetic strengths in the ratio $2:1$, with the same gluino multiplier. Hence the ratio of the two positive limiting diagonal sums belongs to $[1,2]$.

In units of $\sinh(M)b^{4032}D$, the compact $\partial T_1$ and $\partial T_2$ at $t-64$ both tend to minus the electric sum divided by twice the electric sum plus the magnetic sum. The compact $\partial S_1$ tends to the electric minus magnetic sum over that same denominator; $\partial S_2$ has the electric plus magnetic sum there. The resulting limiting intervals are $[-2/5,-1/3]$, $[-2/5,-1/3]$, $[0,1/5]$, $[3/5,2/3]$. The one-tenth tolerance and transport to $t$ therefore bound the upper limit of the normalized determinant by
$$
 -\left(\frac3{10}-\frac1{64}\right)
  \left(\frac{27}{50}-\frac1{20}\right)
 +\left(\frac{11}{25}+\frac1{64}\right)
  \left(\frac{11}{50}+\frac1{20}\right)
 =-\frac{653}{40000}.
$$

### A sufficient inequality using only diagonal clovers

At the same fixed negative mass and $j=t-64$, the following single scalar comparison suffices. Use the signed-vacuum-normalized temporal-spin Gram $G_\sigma$ of the electric and magnetic clovers. Its time derivative below is the original centered difference. Assume
$$
 \liminf_{\substack{N\to\infty,\ 3\mid N\\\mathrm{cubic\ tori}}}
 \frac{2\min\{\partial(G_{+,BB}-G_{+,EE})(j),\,
                   \partial(G_{-,EE}-G_{-,BB})(j)\}}
 {\sinh(M)b^{4032}\displaystyle\sum_{\substack{\sigma=\pm1\\\mathrm{temporal\ spins}}}
       [3G_{\sigma,EE}(l_0)+2G_{\sigma,BB}(l_0)]}\ge\frac15.          \tag{7}
$$
Then
$$
 \limsup_{\substack{N\to\infty,\ 3\mid N\\\mathrm{cubic\ tori}}}
 \frac{P(t)}{Z_N^2D^2\sinh^2(M)b^{8064}}\le-\frac1{10000}.             \tag{8}
$$
The compact ordered reference satisfies (7) with lower bound $1/4$. In the compact diagonal limits above, its numerator has twice the magnetic sum as coefficient, and the denominator has three times the electric plus twice the magnetic sum. The electric sum divided by the magnetic sum is at most two. The signed interacting bound (7) is open.

For the proof use the [original two-spin Ward identities][spin]. They give $\partial S_1+2\partial T_1=\partial c_2$, $\partial S_2+2\partial T_2=\partial c_1$ and
$$
 2P/Z_N^2=\partial S_2\,\partial c_2-\partial S_1\,\partial c_1.
$$
In each temporal spin the real mixed electric–magnetic terms cancel from the real supercurrent mark $\operatorname{Re}\langle u_i-2e_i,u_i\rangle$. This is the magnetic minus electric diagonal. Thus the numerator in (7) is $\partial S_2-|\partial S_1|$. The early diagonal sum in (7) bounds $D$ from above, since the squared full norm is at most twice the sum of its electric and magnetic squared norms. The preceding shift bound costs at most $1/20$ on each supercurrent slope in units $D\sinh(M)b^{4032}$. At $t$ the lower limit of $\partial S_2-|\partial S_1|$ in these units is at least $1/10$.

In the following inequalities measure all slopes in these same units. The full even-spin slope $-\partial c_2$ is nonnegative with transition weights $2\sinh|E_i|\sinh[(N/2-t)|E_i|]A_i$. Replacing the second hyperbolic sine by the cosine in the odd-spin slope costs $o(1)$: after division by the early thermal weight the excess is bounded by $2x\exp[-(N-t-l_0-1)x]$ at $x=|E_i|$. Hence $|\partial c_1|\le-\partial c_2+o(1)$. Replacing $A_i$ by $A_i+\|e_i\|^2$ in the even weights has upper limit at most $1/[4095e\,\sinh(M)b^{4032}]<9/8$, using $x e^{-4095x}\le1/(4095e)$ and $e>163/60$. Cauchy–Schwarz on the electric–full mixed mark gives
$$
 |\partial S_2|
 \le -\partial c_2+2\sqrt{(-\partial c_2)(9/8+o(1))}+o(1).
$$
The same estimates bound $|\partial S_1|$ uniformly. Since $1/500+2\sqrt{(9/8)/500}<1/10$, the lower limit of $-\partial c_2$ is at least $1/500$. In the determinant the upper bound is therefore $-(1/10)(1/500)/2$, proving (8).

For a finite version assume the ratio in (7) is at least $1/5$ at the given cutoff and $t\ge4\,000\,000$. Then
$$
 \frac{P(t)}{Z_N^2D^2\sinh^2(M)b^{8064}}\le-\frac1{20480}.
$$
Indeed the finite supercurrent shift costs at most $[416/(7\cdot4031^2)+416/(7(t+4095)^2)]/[\sinh(M)b^{4032}]<1/20$. Keep the reflected error $\rho=2/[e(t+4095)\sinh(M)b^{4032}]<1/400$. In the same slope units put $U=-\partial c_2$. Cauchy–Schwarz above and the finite reflected tail give
$$
 |\partial c_1|\le U+\rho,\qquad
 \partial S_2\le U+2\sqrt{9U/8}+13\rho/8,\qquad
 \partial S_2-|\partial S_1|\ge1/10 .
$$
Consequently $U\ge1/512$ since $1/512+3/32+13/3200<1/10$. The upper bound on twice the normalized numerator is
$$
 -U/10+\rho\left(U+2\sqrt{9U/8}+13\rho/8-1/10\right)
 \le -U/20 .
$$
Here $2\rho\sqrt{9U/8}\le U/25+225\rho^2/8$ and $0\le\rho\le1/400$. The [Lean replay](WardMomentExtrema.lean) checks this final scalar implication. The transfer and clover estimates supplying its hypotheses are proved above.

A [three-clock test on the original diagonal values](ward_earlier_diagonal_drop.md) ends 4096 steps before the Ward insertion and bounds the finite numerator using a sharp positive spectral moment inequality.

Li Botao, human operator. OpenAI Codex, derivation and 448-bit earlier-clock replay. Distinct OpenAI Codex AI reviewer transfer_review checked the original strip argument, derived the half-circle node selection and short-clock compact limit, and supplied the independent 200-bit compact replay. The same reviewer independently verified (4)–(6) and the period-90 enclosure by a 700-bit Pick-matrix calculation. For the nine-clock current test the reviewer checked both signed parities and the physical normalization, and independently bounded each residual polynomial by exact Sturm isolation of its derivative. The reviewer independently verified the fixed-offset compact limits and transport constants, and derived the supercurrent-only reduction and its two diagonal readings.

[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/bbd6eed0788afefab3b4a2bd42dc1a7285d3b7ec
[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L158-L171
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
[compact]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_physical/determinant/all_period_reference_determinant.md
[free]: finite_thermal_negative_ward.md
[pair]: physical_ward_secant_variance.md
[previous]: ward_clock_interpolation.md
[check]: check_ward_clock_strip.py

[current-slope]: check_ward_earlier_current_slopes.py

[spin]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/positive_mass_spin_order.md#original-two-spin-algebra
