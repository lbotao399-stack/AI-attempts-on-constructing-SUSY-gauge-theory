# Early clover purity for a regular negative Ward endpoint

At $m=-1/2592$, $N=3t$, $\beta=4\log N$, take $h=2048$, $l_0=t-4h$ and $t\ge2^{28}$. Use the [original spin Gram and measured diagonal drop](ward_earlier_diagonal_drop.md). At $+$ the dominant diagonal $D_+$ is electric and at $-$ the dominant diagonal $D_-$ is magnetic. In each spin $U_\sigma$ denotes the other diagonal. Suppose the positive early dominant readings have ratio in $[1/4,4]$ and
$$
 \frac{D_\sigma(l_0+h)-D_\sigma(l_0+2h)}{D_\sigma(l_0)}\ge\frac29,
 \qquad \frac{U_\sigma(l_0)}{D_\sigma(l_0)}\le\frac1{96}.
$$
Then the original signed-vacuum determinants satisfy
$$
 \frac{11}{3906250000}<\frac{h\widehat\delta(t)}{2Z_N^2D_+(l_0)D_-(l_0)}<\frac1{24},
 \qquad \frac{P(t)}{\widehat\delta(t)}<-\frac1{3456h}.                 \tag{1}
$$

## Electric–full slope in each spin

Use the spectral weight at $l_0$ in the original vacuum normalization. For a forward transition of absolute energy $x$, put $X=e^{-hx}$. Between $l_0$ and $t$ its value has multiplier $v=X^4$, its negative centered derivative times $h$ has multiplier $K=h\sinh(x)X^4$, and the earlier difference has multiplier $d=X(1-X)$. Temporarily assign $X=1$ to reversed transitions, so $v=1$, $K=d=0$ there. Their actual earlier differences are nonpositive. The integral of $d$ against the dominant early weight is therefore at least $2D_\sigma(l_0)/9$.

Write $p_\sigma$ for the full clover norm and $Q_\sigma$ for the real electric–full pairing. In the dominant and minority order their forward electric–full slope forms have diagonal coefficients $(K,0)$ or $(0,K)$, respectively, and off-diagonal coefficient $K/2$. To bound $-h\partial Q_\sigma-\alpha p_\sigma$, add $\lambda(U_\sigma-D_\sigma/96)$ in the early weight, subtract $\xi(d-2/9)D_\sigma$ there, and subtract $\eta D_\sigma$. The resulting two-by-two form has entries
$$
 \begin{aligned}
 A&=\mathbf1_{\sigma=+}K-\alpha v-\lambda/96-\xi(d-2/9)-\eta,\\
 B&=K/2-\alpha v,\qquad C=\mathbf1_{\sigma=-}K-\alpha v+\lambda.
 \end{aligned}
$$
At both spins $C>0$ and $AC-B^2>0$ throughout $0\le X\le1$ for the following rational coefficients.

| Spin | $\alpha$ | $\lambda$ | $\xi$ | $\eta$ |
|---|---:|---:|---:|---:|
| $+$ | $13/100$ | $51/100$ | $81/100$ | $1/12000$ |
| $-$ | $-13/100$ | $2/25$ | $1/60$ | $1/37000$ |

The [interval certificate](check_ward_earlier_drop_purity.py) bisects $[0,1]$ into 640 and 1135 dyadic cells respectively, accepting a cell only when the lower endpoints of both inequalities are positive. On the cell touching zero it uses $0\le K\le X^3$, since $h\sinh(u/h)\le\sinh u\le e^u$ for $u=-\log X\ge0$. Thus integrating the form gives a surplus exceeding $\eta D_\sigma(l_0)$ for the temporarily assigned reverse weights. Positivity holds for all relative phases of the two clovers.

Returning a reversed transition to its physical value increases the full norm at $t$. In units of $D_\sigma(l_0)$ its total increase is at most $(33/4)4h/[e(t+8192)]$. Indeed the reversed increment costs $(e^{4hx}-1)e^{-(N-2l_0)x}\le4hx e^{-(t+8192)x}$ against the opposite early weight. The opposite early full weight is bounded by twice the sum of the diagonal weights, hence by $(33/4)D_\sigma(l_0)$. The absolute cost in $-h\partial Q_\sigma$ is at most $8h/[e(t+8191)]$ in the same units. Here the paired opposite electric and full norms cost at most twice the opposite dominant early diagonal, and $\sinh x\le xe^x$. The norm increase has favorable sign when $\alpha<0$. With $e>8/3$ the physical estimates are therefore
$$
 -h\partial Q_+(t)-\frac{13}{100}p_+(t)>\frac{D_+(l_0)}{25000},
 \qquad -h\partial Q_-(t)+\frac{13}{100}p_-(t)>\frac{D_-(l_0)}{250000}.
$$

The [one-drop dominant estimate](ward_earlier_diagonal_drop.md) bounds $D_\sigma(t)/D_\sigma(l_0)$ between $1/81$ and $2/9+16h/[e(t+8192)]$. The same reflected increment gives $U_\sigma(t)/D_\sigma(l_0)\le1/96+16h/[e(t+8192)]<(103/1000)^2$. The full norm therefore lies between $(1/9-103/1000)^2D_\sigma(l_0)$ and $(12/25+103/1000)^2D_\sigma(l_0)$, in particular between $D_\sigma(l_0)/125^2$ and $7D_\sigma(l_0)/20$. In $\widehat\delta/(2Z_N^2)=-p_-\partial Q_+-p_+\partial Q_-$ the $p_+p_-$ terms cancel. This gives the lower bound in (1). For the upper bound the forward slope kernel is below $3/32$. Cauchy–Schwarz gives the sum of the two absolute electric–full slopes in their respective early units at most $(3/32)(1+103/1000)^2+16h/[e(t+8191)]$. Multiplying by $7/20$ yields less than $1/24$. The [numerator bound (2)](ward_earlier_diagonal_drop.md) then gives (1).

## A finite paired spectral counterexample at purity $1/80$

At $t=2^{28}$ take three real rank-one atoms. An atom with forward spin $\sigma$, energy $x$, early weight $w$ and clover amplitudes $(e,b)$ contributes $w e^{-(j-l_0)x}(e,b)^T(e,b)$ at clock $j$ in that spin, and $w e^{-(N-j-l_0)x}(e,b)^T(e,b)$ in the other. This implements exact thermal adjunction. Take the following data.

| Forward spin | Energy | Early weight | Electric | Magnetic |
|---|---:|---:|---:|---:|
| $+$ | $\log(12/5)/h$ | $11/12$ | $1$ | $0$ |
| $+$ | $\log(12/5)/(1000h)$ | $1/12$ | $1$ | $3/8$ |
| $-$ | $\log(50/17)/h$ | $1$ | $-1/9$ | $1$ |

Both full early dominant weights lie in $[999/1000,1001/1000]$. Including every reflected term, the same interval replay gives the following enclosures multiplied by $10^4$.

| Spin | Early dominant difference divided by $D_\sigma(l_0)$ | $U_\sigma(l_0)/D_\sigma(l_0)$ | $-h\partial Q_\sigma(t)/p_\sigma(t)$ |
|---|---:|---:|---:|
| $+$ | $[2228,2229]$ | $[117,118]$ | $[1315,1316]$ |
| $-$ | $[2243,2245]$ | $[123,124]$ | $[-1349,-1348]$ |

Both early drops exceed $2/9$ and both minority fractions are below $1/80$. Yet $h\widehat\delta/(2 Z_N^2p_+p_-)<-32/10^4$. Thus the early $1/32$ hypothesis by itself cannot force a positive denominator by the positive-transfer argument. The calculation concerns admissible spectral Grams. Establishing the sufficient early inputs on the interacting gauge trajectory remains open.

Li Botao, human operator. Internal OpenAI Codex reviewer scope_review derived the Gram certificate and the finite counterexample.
