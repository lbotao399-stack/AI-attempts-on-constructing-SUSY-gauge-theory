# Reconstructing the signed Ward readings at the prescribed clock

Wilson–Majorana B08, [issue 107][issue], input [811e0bee][input]. Use the [original pair law and both signed secants][pair] at $t=N/3$, $3\mid N$. The [massive-QCD calibration][qcd] transports the mark with the density. The [SU(5) marked reading][su5] divides by the vacuum on that history. All clock shifts here use the same signed partition, physical clover sources and two independent histories.

For the denominator secant $X$, numerator secant $Y$, constant $1$, or $F=Y-m_*X$ at bounded trial mass $m_*$, let $Z_F(j)=W(j)\mathbb E_jF$ in the first half of the torus. Thus $Z_X=\widehat\delta/Z_N^2$, $Z_Y=P/Z_N^2$ and $Z_1=W$. Extend the raw readings to the other half using the odd pair factor $\sinh[(N/2-j)v]$ for positive gap $v=E_i-E_j$. At the midpoint this gives zero. A probability is needed only at the reference time $t$.

## An absolute bound on the entire mass cap

Let $l_0$ be a fixed disjoint separation for the original full source and its electric row. In the notation of the pair law, $A_i=\|u_i\|^2$ is the full midpoint weight and $e_i$ is the electric row. The sum of the two early and two reflected thermal norms is
$$
 D=\sum_{i\;\mathrm{transitions}}
 (A_i+\|e_i\|^2)
 \left(e^{(N/2-l_0)E_i}+e^{-(N/2-l_0)E_i}\right).
$$
Take $T=t-l_0-1$ and an integer $1\le k<T$, leaving disjoint cuts for all differentiated sources. Form the signed combination of the neighboring readings
$$
 I_k(F)=
 \sum_{\substack{1\le r\le k\\\mathrm{clock\ offsets}}}
 (-1)^{r-1}\frac{\binom{2k}{k+r}}{\binom{2k}{k}}
                    \big[Z_F(t-r)+Z_F(t+r)\big].
$$
Then
$$
 \left|Z_F(t)-I_k(F)\right|\le
 \frac{8(1+|m_*|)D^2}{\binom{2k}{k}}
 \left(\frac{T-k}{T+k}\right)^{T-k}
 \left(\frac{2k}{T+k}\right)^{2k}.                                      \tag{1}
$$
Use $m_*=0$ for $F=1,X,Y$. Given individual enclosures on the neighboring readings, a common absolute error is multiplied by at most $4^k/\binom{2k}{k}-1$, the absolute sum of the coefficients. A negative upper bound on $I_k(Y)$ after adding both errors certifies $P(t)<0$.

To prove (1), the centered second difference $Hf(j)=f(j-1)-2f(j)+f(j+1)$ multiplies each raw pair by $a(v)=2\cosh v-2$. Expanding $H^k$ gives $Z_F(t)-I_k(F)=(-1)^kH^kZ_F(t)/\binom{2k}{k}$. In the original pair sum the factor $s_i-s_j$, with $s_i=\sinh E_i$, cancels the secant divisor. The electric fraction obeys $A_i|d_i|\le\|u_i\|\|e_i\|\le(A_i+\|e_i\|^2)/2$. Since $|\sinh E|\le e^{|E|}$ and $2\sinh[(N/2-t)v]\le e^{(N/2-t)v}$, each resulting absolute pair term is bounded by
$$
 8(1+|m_*|)(A_i+\|e_i\|^2)(A_j+\|e_j\|^2)
                 e^{(N/2-t)v+|E_i|+|E_j|}.
$$
Here $v\le |E_i|+|E_j|$. Moving both factors to the early or reflected cut leaves at most $e^{-Tv}$. With $q=e^{-v}$ one has
$$
 e^{-Tv}a(v)^k=q^{T-k}(1-q)^{2k}
 \le \left(\frac{T-k}{T+k}\right)^{T-k}
      \left(\frac{2k}{T+k}\right)^{2k}.
$$
The maximum is at $q=(T-k)/(T+k)$. Summing the remaining positive factors gives at most $D^2$, including all degeneracies. The thermal cuts also justify the finite shifts used in this calculation.

Choose $k=\lfloor T/\sqrt2\rfloor$. In units of $D^2$ the upper exponential rate per $t$ of the absolute error is
$$
 \limsup_{N\to\infty}\frac1t
 \log\frac{|Z_F(t)-I_k(F)|}{D^2}
 \le -2\log(1+\sqrt2).                                                    \tag{2}
$$
Indeed at $k/T\to\alpha\in(0,1)$ the logarithm of the bound divided by $t$ tends to
$$
 (1-\alpha)\log(1-\alpha)+2\alpha\log\alpha-(1+\alpha)\log(1+\alpha).
$$
The derivative is $\log[\alpha^2/(1-\alpha^2)]$, with its unique zero at $1/\sqrt2$. The absolute coefficient sum grows only as $O(\sqrt{k})$ by the central binomial coefficient formula. A reflected neighbor cannot return the target itself since $k<t$.

On the [strict subpole strip][pair], $D$ grows at most polynomially in $N$ and the band lower bound (9) there gives $\liminf t^{-1}\log W(t)\ge0$. Hence (2) also holds with $W(t)$ in the denominator on this strip. At the fixed negative mass $m=-1/2592$, (1) still holds in its stated units. A sign determination needs a certified bound on the signed combination of neighboring readings relative to that error.

There is a full-cap sufficient test for a lower rate of $W(t)/D^2$ using two earlier clocks. Let $U(j)=W(j)/(N/2-j)$ before the midpoint. Each positive gap contributes a positive multiple of $\tfrac12\int_{-v}^v e^{(N/2-j)y}\,dy$. Hölder's inequality makes $\log U(j)$ convex. For separated clocks $j<j+d\le t$ with $d>0$, extrapolating its chord gives
$$
 \frac{W(t)}{D^2}\ge
 \frac{N/2-t}{N/2-j}\frac{W(j)}{D^2}
 \left(\frac{U(j+d)}{U(j)}\right)^{(t-j)/d}.
$$
In particular at fixed $j,d$, if $t^{-1}\log[W(j)/D^2]\to0$ and $\liminf U(j+d)/U(j)>(1+\sqrt2)^{-2d}$, (1) has a strictly negative upper error rate in $W(t)$ units. These two physical short-clock estimates at the fixed negative endpoint have yet to be established.

## Optimal use of finitely many neighboring readings

For a fixed positive integer $k$ take all required $t\pm2k$ cuts disjoint, including the extra stencil shifts on the row in question. Under the physical probability at $t$ use the real square-integrable functions $\cosh(rv)$ for $1\le r\le k$. Set $b_r$ to their means, $c_r$ to their means after multiplication by $F$, and $G_{rs}$ to their Gram matrix. The thermal image cancels upon symmetrizing:
$$
 b_r=\frac{W(t-r)+W(t+r)}{2W(t)},\qquad
 c_r=\frac{Z_F(t-r)+Z_F(t+r)}{2W(t)},\qquad
 G_{rs}=\frac{b_{r+s}+b_{|r-s|}}2,\quad b_0=1 .
$$
Let $G^\dagger$ denote the inverse on the range of $G$ and zero on its kernel. Projection of the constant and of $F$ onto these functions gives
$$
 \left|\mathbb E_t F-b^\mathsf{T}G^\dagger c\right|^2
 \le(1-b^\mathsf{T}G^\dagger b)
          \left(\mathbb E_tF^2-c^\mathsf{T}G^\dagger c\right).           \tag{3}
$$
Indeed both coordinate vectors lie in the range, since a null vector represents a function of zero squared norm. The two factors on the right are the squared norms of the orthogonal remainders. This includes repeated gaps. The central positive Wronskian and a positive bound for $\mathbb E_t F^2$, such as [the Gram bound (3)][pair], suffice together with the displayed shifted data. For interval inputs a specified trial vector gives a directly evaluable squared residual, even near a singular Gram matrix.

For fixed $k$ at the physical clock, on the fixed-multiple scale $R$ of [the localization theorem (8)][pair], the first factor in (3) satisfies
$$
 \limsup_{N\to\infty}R^{4k}(1-b^\mathsf{T}G^\dagger b)
                      \le\frac4{\binom{2k}{k}^2}.                        \tag{4}
$$
On $R\to\infty$, $R=o(\beta^{3/56})$ the limit is zero. To verify (4), for fixed $\kappa>2$ put $M=2\cosh(\kappa/R)-2$. On $0\le v\le\kappa/R$, the Chebyshev polynomial $T_k$ defined by $T_k(\cos\theta)=\cos(k\theta)$ obeys $|T_k(2a(v)/M-1)|\le1$. Its constant coefficient in powers of $e^v$ and $e^{-v}$ is
$$
 (-1)^k 2^{2k-1}\binom{2k}{k}M^{-k}\,[1+O_k(M)].
$$
This follows from the leading coefficient $2^{k-1}$ of $T_k$ and the constant coefficient $(-1)^k\binom{2k}{k}$ of $a(v)^k$. Divide by this constant coefficient. The resulting trial residual has constant coefficient one, and all remaining terms belong to the projected span. Its coefficients stay bounded as $R$ increases, so its squared tail is covered by the exponential tilt following (11) in [the physical-clock proof][pair]. On the retained interval, $R^2M\to\kappa^2$. Squaring the reciprocal coefficient gives the upper bound $\kappa^{4k}/[2^{4k-2}\binom{2k}{k}^2]$ after multiplication by $R^{4k}$. Take $\kappa\downarrow2$ on the fixed-multiple scale. On the smaller scales all $\kappa>0$ are allowed, and one takes $\kappa\downarrow0$.

Li Botao, human operator. OpenAI Codex, calculation. Internal OpenAI Codex reviewer `transfer_review` checked the finite projection, both temporal orientations and the scope of the growing- and fixed-order estimates, and supplied the Chebyshev trial for (4). [Exact finite replay](check_physical_ward_secant_variance.py).

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/811e0bee4859f5d93c51c0a97856e0ef7fb67497
[pair]: physical_ward_secant_variance.md
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L158-L171
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
