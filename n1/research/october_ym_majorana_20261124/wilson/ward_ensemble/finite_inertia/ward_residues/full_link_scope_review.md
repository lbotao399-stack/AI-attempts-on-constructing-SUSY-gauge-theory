# The negative sign on a whole temporal-link fiber

Independent AI scope review by OpenAI Codex, Wilson review worker. I checked the temporal spin slots, reconstructed the approximate inverse columns on a different dyadic grid, and bounded the original Wilson residual by integer arithmetic. The two backgrounds are the [archived integer quaternions][archive] at $6^4$, normalized exactly, at masses $-3/4$ and $-7/8$.

### Which block decides the sign

The marked link starts at flattened site $x=0$ and ends at $y=216$. In the sampler basis $\gamma_0=\operatorname{diag}(1,1,-1,-1)$. Write $O$ for the isometric injection of the twelve output slots $(x-,y+)$ and $J$ for the injection of the twelve input slots $(x+,y-)$. The signs denote the $\gamma_0$ eigenspaces. The forward change takes $y-$ to $x-$ by minus the change of the adjoint color rotation. The backward change takes $x+$ to $y+$ by its negative transpose. At this link the thermal seam sign is positive. In the concatenated endpoint order these are output slots $6,\ldots,11,12,\ldots,17$ and input slots $0,\ldots,5,18,\ldots,23$.

For any replacement quaternion $q$, the update has the form $D_q-D=OT_qJ^*$ with $\|T_q\|\le2$. Moreover $\operatorname{rank}T_q\le8$: the relative proper three-dimensional rotation fixes an axis, so each color difference has rank at most two, on two spin components in each direction. The determinant lemma gives
$$
 \frac{\det D_q}{\det D}=\det(I+T_qJ^*D^{-1}O).
$$
If $\eta=\|J^*D^{-1}O\|<1/2$, this ratio never vanishes and the real bare Pfaffian retains its negative central orientation throughout the connected $SU(2)$ link fiber.

### Independent integer residual

Let $a=4+m$, let $g$ be the archived gap of the Hermitian even Schur matrix $H$, and let $B,C$ be the two off-diagonal parity hopping blocks, each of norm at most four. For the parity order even, odd,
$$
 D^{-1}=\begin{pmatrix}0&0\\0&I/a\end{pmatrix}
 +\binom{I}{-C/a}\,aH^{-1}\gamma_5\,(I,\,-B/a),\qquad
 M=\frac1a+\frac{a+16/a}{g}\ge\|D^{-1}\|.
$$
The two archived central values give $M=116824123724964/3293139733<35475$ and $M=56659709759336/1566220325<36177$ in the table's order.

I rounded both components of each proposed solution entry to the nearest multiple of $2^{-40}$, obtaining the dyadic matrix $Y$. For the rational adjoint $R$ of each stored nonzero integer quaternion I rounded each entry to the nearest multiple of $2^{-37}$, with half-integers rounded away from zero. In the resulting Wilson stencil $\widehat D$ I applied the thermal sign to the forward matrix, then transposed that same matrix for the backward hop. The integer multiplication used $2^{37}\widehat R$, $2^{40}\operatorname{Re}Y$, $2^{40}\operatorname{Im}Y$ and the Gaussian-integer spin matrices $1\pm\gamma_\mu$. Thus every real and imaginary component of $\widehat D Y-O$ is a multiple of $2^{-78}$. The following entries are the ceilings of the exact Euclidean lengths of the corresponding signed integer arrays, including both real and imaginary parts.

| Seed | $2^{40}\|Y\|_F$ rounded up | $2^{40}\|J^*Y\|_F$ rounded up | $2^{78}\|\widehat D Y-O\|_F$ rounded up |
|---|---:|---:|---:|
| 810019 | 1474654506014 | 129779425579 | 184667156564765 |
| 810011 | 1670808760112 | 166612503587 | 179908679688759 |

The SHA-256 digests of both input integer fields agree with the [original certificate][archive]. In each direction the forward and backward errors act on orthogonal spin projections. Their combined norm is at most the largest one-link color error, at most $3\cdot 2^{-38}$. Therefore $\|D-\widehat D\|\le 6\cdot2^{-37}$. The table gives
$$
 \|DY-O\|_F\le\|\widehat D Y-O\|_F+6\cdot2^{-37}\|Y\|_F<2^{-30},
$$
$$
 \|D^{-1}O-Y\|_F<36177\,2^{-30},\qquad
 \|D^{-1}O\|<2,\qquad \eta<5/32.
$$
This calculation uses the full thermal residual of the twelve required columns. Singular values printed by a floating-point probe are unnecessary for the certificate.

### Joint exterior and mass neighborhood

The matrix $\gamma_5$ interchanges the two temporal eigenspaces at each endpoint. Since $D^*=\gamma_5D\gamma_5$, one has $\|J^*D^{-1}\|=\|D^{-1}O\|$. The finite-rank inverse formula now yields uniformly in $q$
$$
 \|D_q^{-1}\|\le M+
 \frac{2\|D^{-1}O\|^2}{1-2\eta}<36193 .
$$
Keep $q$ arbitrary, move all other quaternions by chord at most $r=2^{-20}$ from their archived values, and move the mass by at most $2^{-16}$. Each adjoint color rotation moves in norm by at most $2r$. The four complementary-spin directional hopping sums and the mass term change the full operator by at most $b=8r+2^{-16}=3/131072$. Throughout the entire product set,
$$
 \sigma_{\min}(D_q+\Delta D)\ge\sigma_{\min}(D_q)-b>
 \frac{1}{36193}-\frac{3}{131072}>2^{-18}.
$$
The straight mass interpolation and short quaternion geodesics remain in that set. Its real Pfaffian thus has the same negative sign for both archived tubes. On either central exterior, and on every exterior in its tube, the single-link conditional probability of that sign is exactly one at every finite Wilson stiffness.

A sharper lower bound on the bare Pfaffian follows by perturbing the exterior and mass first, while holding the marked link at its archived value. For the resulting baseline $D'=D+E$, $\|E\|\le b$ and the compressed resolvent identity gives
$$
 \|J^*(D'^{-1}-D^{-1})O\|\le
 \|J^*D^{-1}\|\frac{b}{1-Mb}\|D^{-1}O\|
 <\frac{12}{22541}<\frac1{1024}.
$$
Thus $\|J^*D'^{-1}O\|<1/6$. At most eight eigenvalues of $I+T_qJ^*D'^{-1}O$ can differ from one and each has modulus at least $2/3$. The square of the Pfaffian ratio equals the determinant ratio. With the [archived baseline Schur gap throughout the box][archive],
$$
 |P_q|>(2/3)^4\,|P_{\rm baseline}|>
 (2/3)^4(2^{-14})^{3888}.
$$
Choose a spanning tree avoiding the marked link. After gauge fixing the tree, 3888 remaining links obey the radius constraint and the marked link is free, so the gauge-saturated tube has Haar probability at least $[8r^3/(3\pi^3)]^{3888}$. The six affected plaquette prices increase the earlier action ceiling by at most twelve, to 782 and 789 respectively. Dividing by the previous global Pfaffian upper bound gives for this tube under the original absolute vacuum probability
$$
 \Pr_{\rm abs}(\mathrm{tube})\ge
 \left[\frac{8r^3}{3\pi^3}\right]^{3888}
 e^{-\beta W}(2/3)^4\,2^{-18\cdot3888},
 \qquad W=782\ \text{or}\ 789 .
$$
### The positive flat exterior at every real mass

At the flat $6^4$ field, let $p_0=(2j+1)\pi/6$ be a thermal momentum and let the three spatial momenta be $p_i=2j_i\pi/6$, with each integer label from zero through five. Put $d=4+m-\sum_{i\,\mathrm{spatial\ axes}}\cos p_i$ and $s=\sum_{i\,\mathrm{spatial\ axes}}\sin^2p_i$. The scalar denominator of the free inverse is $h-2d\cos p_0$ for $h=d^2+1+s$. Because $\sin^2 p_0\ge1/4$, the free operator has singular gap at least $1/2$ and has positive orientation by increasing the real mass to infinity.

The same-site blocks of $J^*D^{-1}O$ vanish: its scalar part sends opposite spin spaces to zero and its spatial sine terms cancel in the free Fourier sum. The cross-site block from $y+$ to $x+$ has Fourier numerator $e^{-ip_0}(d-e^{ip_0})$. The one from $x-$ to $y-$ has its complex conjugate. After temporal reflection the two equal $kI_6$ with
$$
 k=\frac1{1296}\sum_{\substack{p\\\mathrm{thermal\ and\ spatial\ momenta}}}
    \frac{d\cos p_0-1}{h-2d\cos p_0}.
$$
In $I+T_qJ^*D^{-1}O$ this gives two spin copies each of $(1+k)I_3-kR$ and its transpose, with $R$ the adjoint rotation of the marked link. The free-to-updated Pfaffian ratio, once positivity is established along the link path, is $\det[(1+k)I_3-kR]^2$.

In $1+2k$ the summand is $(d^2+s-1)/(h-2d\cos p_0)$. There are $8,48,96,64$ spatial triples with respectively zero, one, two, or three coordinates having $\sin^2 p_i=3/4$. If none do, two temporal modes have denominator at least one, and the other four have denominator at least $1/4$; the temporal mean is at least $-3$. If one does, each denominator is at least $3/4+1/4=1$ and the numerator at least $-1/4$. For the other classes $s=3/2,9/4$ and the numerator is positive. Since the mean of $\cos p_0$ is zero, convexity of the reciprocal gives the lower bound $(d^2+s-1)/(d^2+s+1)\ge(s-1)/(s+1)$. Hence for all real $m$,
$$
 1+2k\ge\frac{-24-12+96/5+320/13}{216}=\frac{127}{3510}>0.
$$

I also checked the stronger rational estimate. The six temporal cosines are $0,\sqrt3/2,-\sqrt3/2$ with multiplicity two apiece. Their reciprocal denominator sum is
$$
 \frac2h+\frac{4h}{h^2-3d^2},\qquad
 h^2-3d^2=(d^2+s-1/2)^2+3s+3/4 .
$$
For each of the 19 distinct spatial pairs $(\sum_i\cos p_i,s)$, bound $d^2$, $h$ and the displayed square over each closed interval $j/8\le4+m\le(j+1)/8$. Multiply the lower endpoint for the numerator by the lower bound of the reciprocal sum if that endpoint is nonnegative, and by the upper bound otherwise. Summing with spatial multiplicities and dividing by 1296 gives lower bounds on all 128 intervals $-64\le j\le63$. Their least value occurs at $j=-1,0$; the floor of $2^{32}$ times that rational number is $1814937785$, proving a strict bound above $2/5$. On $|4+m|\ge8$, $|d|\ge5$ and each summand is at least
$$
 \frac{d^2+s-1}{(|d|+1)^2+s}\ge\frac{|d|-1}{|d|+1}\ge\frac23 .
$$

Each color block is normal. Its singular values are one and the two equal distances $|1+k-ke^{i\phi}|$ at the rotation angle $\phi$ of $R$. Their minimum is at least $\min(1,|1+2k|)>2/5$. Along the whole orbit the positive Pfaffian ratio is therefore greater than $(2/5)^4$. The same block bound and $\|D_{\rm free}^{-1}\|\le2$ give by the inverse update $\|D_q^{-1}\|\le2+2\cdot2^2(5/2)=22$. If every other link lies within quaternion chord $1/256$ of identity, the full singular gap is at least
$$
 \frac1{22}-\frac8{256}=\frac5{352}>0
$$
for every marked quaternion and every real mass. Thus every such exterior has conditional positive sign one. As above, a tree avoiding the marked link gives this gauge-saturated positive tube Haar probability at least $[8(1/256)^3/(3\pi^3)]^{3888}$.

### All even thermal periods

Let $N_t\ge2$ be even and let the three periodic spatial extents be arbitrary integers at least three. The same spin projection and adjoint rotation determinant hold. At a link crossing the time seam both the hopping update and each cross-site Fourier block acquire a minus sign, so their product is unchanged.

At fixed spatial triple set $\Delta=\sqrt{h^2-4d^2}=\sqrt{(d^2+s-1)^2+4s}$. For $\Delta>0$ put $u=2d/(h+\Delta)$, with $|u|<1$. The elementary Poisson expansion gives
$$
 \frac1{h-2d\cos p_0}
 =\frac1{\Delta}\left(1+2\sum_{\substack{j\ge1\\\mathrm{Fourier\ harmonics}}}u^j\cos(jp_0)\right).
$$
The mean of $\cos(jp_0)$ at antiperiodic momenta vanishes unless $j=lN_t$, when it equals $(-1)^l$. The temporal mean $L$ of the summand of $1+2k$ is therefore
$$
 L=\frac{d^2+s-1}{\Delta}\,\frac{1-u^{N_t}}{1+u^{N_t}}\le1 .
$$
When $\Delta=0$, one has $s=0,d^2=1$ and the original summand is identically zero at the thermal momenta. If $d^2+s-1<0$, evenness of $N_t$ bounds $L$ below by $(d^2+s-1)/\Delta$. For $s>0$ this increases with $d^2$ and at zero equals $(s-1)/(s+1)$. For $s=0$ the lower bound is $-1$. If $d^2+s-1\ge0$, convexity of the reciprocal and the zero temporal cosine mean give $L\ge(d^2+s-1)/(d^2+s+1)\ge(s-1)/(s+1)$. This also gives the stronger analytical $6^4$ result $1+2k\ge[-8-48/7+96/5+320/13]/216=61/455$ by its exact spatial multiplicities.

Each of the three independent spatial variables $\sin^2p_i$ lies in $[0,1]$ and has mean $1/2$, including at odd periods at least three. The function $(s-1)/(s+1)$ is concave in each such variable. The chord inequality in each coordinate bounds its average below by replacing each coordinate by an independent fair Bernoulli variable. Thus on every such torus
$$
 \frac1{16}=\frac{-1+3\cdot0+3/3+1/2}{8}
 \le 1+2k\le1,\qquad
 \frac{P_q}{P_{\rm free}}\ge2^{-16}.
$$
These ratios concern every real mass and every replacement of a single temporal link. For a volume-uniform inverse bound at a fixed mass, write $c_\mu=\cos p_\mu$. The squared free singular value is
$$
 (4+m)^2+4-2(4+m)\sum_{\mu\,\mathrm{axes}}c_\mu
 +2\sum_{\mu<\nu\,\mathrm{axis\ pairs}}c_\mu c_\nu .
$$
It is affine in each $c_\mu$ separately, hence its minimum on the cube occurs at a vertex and equals $\min_{0\le j\le4}(m+2j)^2$. The time sine gives a separate lower bound $\sin^2(\pi/N_t)$. Let $M$ be the reciprocal of the larger of $\sin(\pi/N_t)$ and $\min_{0\le j\le4}|m+2j|$. Then
$$
 \|D_q^{-1}\|\le M+32M^2 .
$$
Indeed $\|D_{\rm free}^{-1}\|\le M$, $\|T_q\|\le2$, and the mixed endpoint inverse factor has norm at most 16. At fixed positive distance from the five masses $0,-2,-4,-6,-8$ the inverse and a positive exterior radius are uniform in all the periods. At the five masses the displayed inverse estimate retains its dependence on $N_t$.

The sign statements concern the selected link and the stated exteriors. The bounds are on full-link conditional orientations and the probabilities of the specified tubes. An integrated Ward numerator requires a separate estimate.

[archive]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9b2e8f4848c79719b73e729ae70890fe2370729e/n1/research/october_ym_majorana_20261124/wilson/ward_ensemble/finite_inertia/README.md
