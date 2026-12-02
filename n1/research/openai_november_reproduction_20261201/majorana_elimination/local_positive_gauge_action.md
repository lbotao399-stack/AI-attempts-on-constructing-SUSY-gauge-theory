# A positive local gauge action for the original signed source readings

Wilson–Majorana B08/C14, [Issue 107][issue], input [19d2723d][input]. Human operator Li Botao. OpenAI Codex calculation. Massive QCD's [`sheer`][qcd] takes the integrated norm of the entire source coefficient as input. Chiral SU(5)'s [`paid`][chiral] retains the partition in a marked reading. The earlier [positive polynomial gauge law][prior] uses a logarithm approximation and a majority cutoff on its box-gap window. Here a two-sided spectral bound controls all undivided degrees and the response to a single changed link. On the [angular mass interval][angular] both operations can be realized with an explicit locally defined positive sampling action for the original adjoint Majorana field.

Use $N$ sites per side, $3\mid N$, $V=N^4$, $\beta=4\log N$ and $-b_0/\beta\le m\le0$ on the stated bare cap with fixed $0<b_0<77/100$. The clipping theorem supplies $b=c_{b_0}/\beta$, $t=b/4$ and $1\le Z_{H_b}/Z_m\le1+Ce^{-c\beta^2}$ for the original signed partition $Z_m$. Here $H_b$ multiplies $\max(b,\sigma)$ over the singular pairs of the original thermal Wilson matrix $D_m$. Write $X=D_m^\dagger D_m$, whose spectrum lies in $[0,81]$. Keep $k=\lceil\beta^2+\log_2 V\rceil$ and the majority polynomial $B_{2k+1}$ from the [fixed-pole calculation][smooth]. All bounds below hold for sufficiently large $N$ on this interval.

## A polynomial cutoff with a uniform spectral floor

Write $T_r$ for the Chebyshev polynomial satisfying $T_r(\cos\theta)=\cos(r\theta)$ and take $r=\lceil9/(2t)\rceil$. Put
$$
 p(x)=\frac{T_r((81+4t^2-2x)/(81-4t^2))^2}
             {T_r((81+4t^2)/(81-4t^2))^2},\qquad 0\le p(x)\le1 .
$$
On $[0,4t^2]$ it decreases from one. On $[4t^2,81]$ its maximum is $T_r((81+4t^2)/(81-4t^2))^{-2}$. Since $\operatorname{arcosh}((81+4t^2)/(81-4t^2))=2\operatorname{artanh}(2t/9)$, the maximum tends to $1/\cosh^2(2)<1/4$. At $x=t^2$ the numerator's hyperbolic argument times $r$ tends to $\sqrt3$, giving $p(t^2)\to\cosh^2(\sqrt3)/\cosh^2(2)>9/16$. The bounds $\cosh(\sqrt3)>29/10$ and $\cosh(2)<19/5$ follow from their positive series and a geometric remainder.

For $y\le1/4$ the binomial tail gives $B_{2k+1}(y)\le(\sqrt3/2)^{2k+1}$. For $y\ge9/16$, its complementary tail is at most $(\sqrt{63}/8)^{2k+1}$. Thus
$$
 Q(x)=x+2t^2 B_{2k+1}(p(x))\ \ge\ \max(x,t^2),\qquad
 0\le Q(x)-x\le 2t^2(\sqrt3/2)^{2k+1}\quad(x\ge4t^2).
$$
Indeed on $x\le t^2$ the majority exceeds $1/2$. On $x\le4t^2$ we also have $Q(x)\le6t^2<b^2$. The matrix $Q(X)$ has condition number at most $(81+2t^2)/t^2$ and stencil radius at most $4r(2k+1)$ fine hops. Taking $\det Q(X)^{1/4}$ multiplies $\sqrt{Q(\sigma^2)}$ over skew pairs. This gives a positive sea with the [same near-unity signed normalization][smooth].

The degree scale is necessary for this scalar lift specification. If a polynomial shift $q$ has $q(0)\ge t^2$ and $|q(x)|\le\epsilon t^2$ on $[4t^2,81]$, $0<\epsilon<1$, then
$$
 \deg q\ge \frac{\operatorname{arcosh}(1/\epsilon)}
                   {2\operatorname{artanh}(2t/9)} .
$$
Map the interval to $[-1,1]$ and divide by $\epsilon t^2$. At an exterior point the magnitude of a degree-$j$ polynomial bounded by one on $[-1,1]$ is at most $|T_j|$ there. Otherwise subtract a multiple of that polynomial from $T_j$ matching its exterior value with multiplier of modulus less than one. The $j+1$ alternating extrema of $T_j$ force $j$ interior zeros in addition to the exterior zero. This proves the lower bound for a uniform scalar approximation on the entire interval.

## Removing the determinant from the sampling action

Set $a=t^2$, $\rho=(9-t)/(9+t)$, $u(x)=(81+a-2x)/(81-a)$ and $d=\lceil9k/t\rceil$. Approximate the logarithm on $[a,81]$ by
$$
 h_d(x)=2\log((9+t)/2)
     -2\sum_{\substack{1\le j\le d\\\mathrm{Chebyshev\ orders}}}
                    \rho^j T_j(u(x))/j .
$$
The identity $x=((9+t)/2)^2(1-2\rho u(x)+\rho^2)$ gives the expansion by taking the real part of the logarithm series on $u=\cos\theta$. The uniform tail is bounded by $2\rho^{d+1}/((d+1)(1-\rho))$, with $\rho^d\le e^{-2k}$. For $0\le x\le a$, $1\le T_j(u(x))\le(\rho^{-j}+\rho^j)/2$, hence $|h_d(x)|\le C(1+\log d)$. Use the real polynomial
$$
 L(x)= B_{2k+1}(p(x))\log(4a)
            +[1-B_{2k+1}(p(x))]h_d(x).
$$
For some $\delta=Ce^{-ck}$, its full spectral bounds are
$$
 \log\max(x,a)-\delta\le L(x)\le\log\max(x,b^2)+\delta,\qquad
 |L(x)-\log x|\le\delta\quad(x\ge4a).
$$
On $[0,a]$ the coefficient of $h_d$ costs at most $(\sqrt{63}/8)^{2k+1}$, which absorbs its logarithmic size. On $[a,4a]$ the two exact comparison logs are ordered as $\log x\le\log(4a)\le\log b^2$. Above $4a$ the coefficient of $\log(4a)$ is exponentially small. The scaling of $k,t$ absorbs the logarithmic factors uniformly.

Use the original Wilson gauge action $\beta E$ and the positive weight
$$
 W(U)=\exp\big[\tfrac14\operatorname{Tr} L(X(U))\big],\qquad
 -\beta E(U)+\log W(U)=-\beta E(U)+\tfrac14
 \sum_{v\,\mathrm{lattice\ sites}}\operatorname{tr}_{\mathrm{spin,color}} L(X(U))_{vv}.
$$
Each site term is gauge invariant and bounded in magnitude by $C(1+|\log t|)$. It depends only on a ball of radius $2\deg L\le 4r(2k+1)+2d$ through the original closed Wilson paths, including the thermal signs. The complete action has an exact real polynomial expression. No determinant or inverse occurs in its evaluation.

The spectral inequalities summed over the $12V$ spin-color coordinates give
$$
 e^{-3V\delta}H_t\le W\le e^{3V\delta}H_b,\qquad
 e^{-3V\delta}\le W/p_m\le e^{3V\delta}
 \quad(p_m>0,\ \sigma_{\min}(D_m)\ge2t).
$$
The first lower bound implies $Z_W/Z_m\ge e^{-3V\delta}$ since $H_t\ge |p_m|$. The upper bound and the angular theorem give $|Z_W/Z_m-1|\le Ce^{-c'\beta^2}$, since $\log V=\beta$. The probability under the normalized $W$ law of $p_m\le0$ or $\sigma_{\min}<2t$ is at most $Ce^{-c'\beta^2}$ by integrating $H_b-p_m\ge H_b/2$ there. At a singular field every oriented undivided cofactor obeys $t^l|p_R|/W\le e^{3V\delta}$ for $2l$ orthonormal marked rows. These bounds supply the same good-set Wick comparison and exceptional-set integral as in [equations (2)–(4)][smooth]. In particular the full weighted source error through saturation has first and second moments bounded by $Ce^{-c'\beta^2}$. With the fixed-pole valence contraction the complete two-history Ward error at $N/3$ is at most $CN^C e^{-c_1\beta^2-c_2N/\beta}$. The signed normalization and all physical rows are those of $D_m$.

## One-link conditional law

The total variation of $L$ on $[0,81]$ is at most $C(1+|\log t|+\log d)$. Indeed $h_d$ increases on $[0,a]$. On $[a,81]$ the derivative tail from $1/x$ is bounded by
$$
 \frac4{81-a}\sum_{\substack{j>d\\\mathrm{Chebyshev\ orders}}}j\rho^j
 \le C(k+1)t^{-2}e^{-2k}
$$
using $\sup_{[-1,1]}|T'_j|\le j^2$. Thus its variation on that interval is at most $\log(81/a)+1$ for large $N$. The gate $B_{2k+1}(p)$ decreases on $[0,4a]$. On $[4a,81]$ it has at most $2r(2k+1)$ monotonicity intervals and range bounded by $(\sqrt3/2)^{2k+1}$. Apply the product variation inequality to $L=h_d+B_{2k+1}(p)(\log(4a)-h_d)$.

Changing a single gauge link changes $D_m$ on at most two endpoint fibers, of combined dimension 24, so the rank change of $X$ is at most 48. By the min-max principle its eigenvalue counting function changes by at most 48 at each real threshold. Integrating that difference against $L'$ yields
$$
 |\log W(U')-\log W(U)|\le12\operatorname{Var}_{[0,81]} L\le C\log\beta .
$$
At fixed exterior links the conditional Radon–Nikodym derivative against the pure Wilson one-link law is $W/\mathbb E_{\rm Wilson,link}W$. It lies between $\beta^{-C}$ and $\beta^C$. This provides a local positive reference for the November marked comparison on the angular interval. The lower interacting Ward endpoint on one common cutoff trajectory remains open.

[Exact algebraic checks](check_local_positive_gauge_action.py). Distinct internal OpenAI Codex reviewer `transfer_review` checked the spectral cutoff, degree bound, logarithmic action, total variation, one-link comparison and transfer to the complete separated sources.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/19d2723d
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Reservoir/Norm.lean#L17-L21
[chiral]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
[angular]: all_period_clipped_normalization.md
[smooth]: smooth_graded_proposal.md
[prior]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/soft_gauge_law.md
