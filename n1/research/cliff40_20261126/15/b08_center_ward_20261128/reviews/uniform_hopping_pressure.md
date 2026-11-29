# Uniform approximation of the Wilson–Majorana pressure by finite hopping moments

Independent calculation by OpenAI Codex, 29 November 2026, issue 149. Fix any integer period $N\ge36$, $V=N^4$, arbitrary fundamental links, and the original thermal spin seam. The oriented vacuum factor is $P_m=\operatorname{Pf}(CD_m)/\operatorname{Pf}C$, with $D_m=(4+m)I-B$ and the original hopping matrix $B$ on $12V$ spin-colour coordinates. For $m>0$, $\operatorname{Re}D_m\ge mI$, so $P_m>0$ by continuation to its positive leading coefficient. Real parts of the principal eigenvalue logarithms give $\log P_m=\tfrac12\log|\det D_m|$.

### Unrestricted positive mass

For an integer $K\ge1$ retain the following explicit linear combination of the original hopping moments through degree $K$:

$$
6\log(8+m)-
\frac{1}{2V}\sum_{\substack{1\le k\le K\\\mathrm{logarithm\ series}}}
\frac{1}{k(8+m)^k}
\sum_{\substack{0\le j\le k\\\mathrm{hop\ counts}}}
{k\choose j}4^{k-j}\operatorname{Re}\operatorname{Tr}B^j .
\tag{1}
$$

Each trace is a sum of gauge-invariant rooted closed walks. Terms retain their Clifford order, adjoint transport and actual signs on crossing the temporal seam. Their spatial density is the normalized sum of the local rooted traces over sites. Walks of odd length below $N$ vanish, and on even periods all odd lengths vanish. Formula (1) keeps any allowed winding walks on odd periods.

Here $r=8/(8+m)$, $J=\max(K,16N^2)$ and $E_1(y)=\int_y^\infty e^{-v}\,dv/v$ for $y>0$. The absolute error per fine site between (1) and $V^{-1}\log P_m$ is bounded by

$$
\boxed{\frac{6144\,r^{K+1}}{K^2}
+\frac4V E_1\!\left(J\log(1+m/8)\right).}\tag{2}
$$

To prove this, set $W=(4I+B)/8=I-D_0/8$. Each of the four directional hops in $B$ is unitary. Thus every eigenvalue $z$ of $D_0$ obeys $|4-z|\le4$, giving $|z|^2\le8\operatorname{Re}z$. It follows that

$$
|1-z/8|^2\le1-\operatorname{Re}z/8,\qquad
|1-z/8|^k\le e^{-k\operatorname{Re}z/16}.
$$

In a unitary Schur basis for $D_0$, the diagonal of its Hermitian part consists of the real parts of its eigenvalues, with algebraic multiplicity. Scalar Jensen in each basis vector then gives $|\operatorname{Tr}W^k|\le\operatorname{Tr}e^{-(k/16)\operatorname{Re}D_0}$. This argument bounds the complete trace and requires no normality. Since $\|W\|\le1$ and $r<1$, expanding $\log(I-rW)$ converges in norm and the binomial theorem gives exactly (1).

For the heat bound let

$$
b_\nu(t)=N^{-1}\sum_{\substack{0\le j<N\\\mathrm{temporal\ Fourier\ modes}}}
e^{-t[1-\cos(2\pi(j+\nu)/N)]},\qquad \nu=0,1/2.
$$

The [thermal holonomy bound](../../b08_kinetic_normalization/spectral/thermal_holonomy_heat_bound.md) gives

$$
\frac1{12V}\operatorname{Tr} e^{-t\operatorname{Re}D_0}
\le \frac23 b_0(t)^4 +\frac13 b_0(t)^3b_{1/2}(t)
\le \frac{8}{t^2}+\frac2{3V}\mathbf1_{t>N^2}.\tag{3}
$$

For the first inequality, expand the real Wilson Laplacian exponential in closed walks with positive scalar coefficients. The normalized adjoint trace is at most one on an even temporal winding. On an odd winding the thermal minus gives at most $1/3$, since every $SO(3)$ trace is at least $-1$. On both parities the majorant equals $2/3+(1/3)(-1)^{\rm winding}$, giving (3). For the second inequality, $b_{1/2}\le b_0$ by the same scalar walk expansion. At $t\le N^2$, $1-\cos(2\pi j/N)\ge8\operatorname{dist}(j,N\mathbb Z)^2/N^2$. Gaussian integral comparison gives $b_0\le1/N+\sqrt{\pi/(8t)}<5/(3\sqrt{t})$ and $(5/3)^4<8$. At $x=t/N^2\ge1$ the integer and half-integer Gaussian tails give $Nb_0\le1+3e^{-8x}$ and $Nb_{1/2}\le3e^{-2x}$ by summing geometric majorants. Since $1+3e^{-8x}<2$, subtracting the periodic zero mode from the right heat expression gives at most $[64e^{-8x}+8e^{-2x}]/V<8/t^2$. These counts include the unpaired extreme Fourier mode on either parity of $N$.

Insert (3) at $t=k/16$ in the tail $6\sum_{k>K}r^k|\operatorname{Tr}W^k|/(12Vk)$. The bounds $\sum_{k>K}k^{-3}\le1/(2K^2)$ and $\sum_{k>J}r^k/k\le E_1(J\log(1/r))$ give (2). Differentiating the same uniformly convergent series locally at $m>0$ bounds the error in its **fine-field mass derivative** by

$$
\frac{12288\,r^{K+1}}{(8+m)K}+\frac{4r^{J+1}}{Vm}.\tag{4}
$$

Taking the spatial links trivial and the flat temporal holonomy $i\sigma_3$ makes two adjoint colours periodic after the thermal sign. Exactly eight spin-colour coordinates then have zero eigenvalue of $D_0$. The other eigenvalues stay nonzero at this fixed period. Hence $V^{-1}\log P_m-(4/V)\log m$ has a finite limit as $m\downarrow0$. Any fixed-degree expression (1) stays finite there. The coefficient $4/V$ of the very-small-mass logarithm in (2) is sharp. For fixed $m>0$ inequality (2) is uniform over fine fields and periods. For a sequence $m_N\downarrow0$, the additional term tends to zero whenever $\log^+(1/m_N)/N^4\to0$, where $\log^+u=\max(0,\log u)$.

### Negative mass on an accretive sector

Suppose $-1/2592\le m\le0$, $|m|\le u$ and $\operatorname{Re}D_m\ge hI$ with $h>0$. Choose any $s>0$ with $us\le1$. Take $T=K/16$, and $a=4+m$. Use the [Frullani hopping polynomial](physical_orbit_odds.md) with time cutoff $T$,

$$
6\log a+6E_1(aT)-
\frac1{2V}\sum_{\substack{1\le k\le K\\\mathrm{hop\ counts}}}
\frac{\operatorname{Re}\operatorname{Tr}B^k}{k!}
\int_0^T e^{-at}t^{k-1}\,dt .\tag{5}
$$

Its absolute error per site is at most the sum of the next three terms:

$$
\begin{aligned}
&\frac{8}{K+1}(e/4)^{K+1},\\
&6e\,\mathbf1_{T<s}\left[\frac4{T^2}+
 \frac{2}{3V}\log^+\frac{s}{\max(T,N^2)}\right],\\
&6e\left[\frac8{s^2}+\frac2{3V}\mathbf1_{s>N^2}\right]
              e^{hs} E_1\!\left(h\max(T,s)\right).
\end{aligned}\tag{6}
$$

Indeed the integrated short-time Taylor tail is at most $6\sum_{k>K}(4T)^k/(k\,k!)$, since $a>0$ and $\|B\|\le4$. The first omitted factorial term is at most $(e/4)^{K+1}$, and successive ratios are at most $1/4$. For $T<t<s$, Schur and (3) applied to $D_0$ bound $|\operatorname{Tr}e^{-tD_m}|/(12V)$ by $e^{ut}$ times (3). For $t\ge s$, factor each eigenvalue majorant at $s$. The same normalized trace is bounded by $e^{-h(t-s)}e^{us}$ times the right side of (3) at $s$. Integration against $6\,dt/t$ proves (6). In particular the long tail tends to zero at each fixed accretivity margin as $K$ increases.

For the [temporal marginal good sector](../physical_period/temporal_marginal.md) put $D=18\beta+24$, and take a fixed $c_0>0$ with $u=c_0/D$ bounding the running interval there. The proof of (5)–(6) needs only $4+m>0$, so it also applies on that entire running interval. Take $s=D/c_0$ and $K=\lceil16s\rceil$. Then $T\ge s$, $s<N^2$ eventually and the last term in (6) is at most

$$
\frac{48e c_0^2}{D^2}\left[1+\log\!\left(1+\frac{c_0}{hD}\right)\right].
$$

Here $e^z E_1(z)=\int_0^\infty e^{-y}\,dy/(z+y)\le1+\log(1+1/z)$ by splitting at one. For $h\ge cD^{-7/6}$ this gives a pressure-density error bounded by a constant times $D^{-2}(1+\log D)$ as $D$ grows. At a fixed strict running margin $h\ge c/D$ it is bounded by a constant times $D^{-2}$. All constants are independent of the fine field and prescribed temporal links within the sector. Only $K$ proportional to $D$ is needed for these **per-site** errors.

### The physical Wilson weight and the recovered October gauge output

Let $\epsilon$ be the applicable per-site error from (2) or (6). Exponentiating $V$ times (1) or (5) gives a positive replacement for the sea. Multiplication by the original Wilson density $e^{-\beta E}$ retains its action exactly. Integrating either weight against the same positive measurable mark, gauge transition density or fixed-output likelihood of any finite chain of [recovered October gauge steps](../physical_period/local_sea.md) puts the ratio of its two unnormalized masses in $[e^{-V\epsilon},e^{V\epsilon}]$, provided the marked integral is positive and finite. The pressure-density error for the partition function or marked partition function is therefore at most $\epsilon$. The normalized coarse-output likelihood has error at most $2\epsilon$ in its log divided by the incoming fine volume. These are likelihood statements on the full gauge space for positive mass and on the common restricted sector for (6). A bounded error per fine site may still allow an exponentially large total likelihood ratio.

At negative running mass, let $q<1/2$ bound the probability of the complement of the good set in the original absolute sea, with or without the specified mark. If $Z_{\rm good}$ is the exact restricted mass, the absolute bad mass is at most $qZ_{\rm good}/(1-q)$. The unrestricted signed mass divided by $Z_{\rm good}$ lies in $[(1-2q)/(1-q),1/(1-q)]$. Thus the preceding unnormalized pressure error for the unrestricted signed integral against that mark increases by at most $V^{-1}\log[(1-q)/(1-2q)]$. The temporal marginal theorem supplies its stated $q$ uniformly conditional on all temporal links, hence also after any positive reweighting depending only on those links.

For a general October observation, let $q(y)$ be the conditional bad probability at coarse output $y$ under the pushed absolute sea. Its mean under that output law equals the unconditional bad probability, at most $q$. Hence $q(y)\le\eta$ outside a set of coarse absolute-sea probability at most $q/\eta$, for any $q<\eta<1/2$. On these outputs the signed marked bound uses $\eta$; normalization also incurs the unconditional partition bound. If a particular recovered observation has likelihood contrast at most $C_y$ over fine inputs, its bad-to-good odds are at most $C_yq/(1-q)$ by comparing the two positive integrals. This gives a bound at that output whenever $C_y q<1-q$. None of these pressure estimates evaluates a signed Ward insertion.
