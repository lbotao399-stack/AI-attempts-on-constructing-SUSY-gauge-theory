# The one-loop lower coefficient throughout the nonnegative bare mass cap

Issue 149, Wilson–Majorana B08/C14, input `1562e8486c8e686187a13f5ddb12b49caa81767a`. Li Botao, human operator. OpenAI Codex, calculation. Write $\Lambda_+(N,m),\Lambda_-(N,m)$ for the top physical even and odd transfer eigenvalues on the spatial torus of side $N$, with stiffness $\beta=4\log N/K$ and fixed $K>0$. For all integer spatial periods,
$$
 \liminf_{N\to\infty}\inf_{0\le m\le1/2592}
 \left\{(1+m)\beta\left[\log\frac{\Lambda_+(N,m)}{\Lambda_-(N,m)}
                        -\log(1+m)\right]+\frac{31123}{3696}m\right\}
 \ge b_{\rm pole}.                                                    \tag{1}
$$
Here $b_{\rm pole}$ is the original Wilson one-loop coefficient in stiffness units. At the fixed positive Ward endpoint $m=1/2592$ the lower limit before multiplication by $1+m$ is strictly greater than
$$
 \frac{26057112/10^7-31123/(3696\cdot2592)}{1+1/2592}
 =\frac{13}{5}+\frac{1092256153}{748728750000}.                        \tag{2}
$$
The positive-spin and negative-spin Ward Grams also improve on the compatible cubic tilings. At any fixed $0<\epsilon<1$ put $b(m)=b_{\rm pole}-31123m/3696-\epsilon$ and $k=\log(1+m+b(m)/\beta)$. Uniformly on the nonnegative mass cap, for $t=N/3+j$, $j=0,\pm1$, all spatial momenta and the respective dominant/minority plane order of [the original Gram bound (1)](../reviews/massive_maxwell_decay.md),
$$
 0\preceq G_\sigma(t)\preceq C_\epsilon\frac{g^2e^{-kt}}N
    \begin{pmatrix}\beta&0\\0&(m+b(m)/\beta)^{-1}\end{pmatrix}.       \tag{3}
$$
These are the original vacuum-normalized plane matrices. The signs of their two independent-history Ward combinations require relative control of their entries.

## Choosing the tilt penalty at positive limiting mass

First take a mass sequence $m_N\to m>0$ inside the cap. Use the fixed constrained-box penalty $\lambda=1/(7m)$. For any fixed candidate coefficient $b>0$ set $a=1+m_N+b/\beta$ and use slow coefficient $1+m_N-1000/\beta$ on bonds incident to a marked time layer. Both positive slope bounds exist for all sufficiently large $N$. In the weighted Wilson decomposition (6) write $A$ and $J$ for the row deficit $a-c_{t,s}$ and its average on the two incident hops, respectively. For a vector $f$ the difference $D_h-D_0$ has (i) the diagonal term $Af$, (ii) the covariant temporal difference with spin coefficient $1-c_{t,s}$, and (iii) the diagonal $-(b/\beta)f$. Their individual squared norms are bounded by $2(a-a^{-1})(f,Jf)$, $2(a-1)^2(f,Wf)$, and $b^2\|f\|^2/\beta^2$. Here $W$ is the covariant four-dimensional half-Laplacian. [Transported row identities (6)–(7)](../reviews/massive_maxwell_decay.md#a-coefficient-of-five-halves-from-the-october-dirac-squares)

Use the squared-norm inequality $\|x+y\|^2\le(1+d)\|x\|^2+(1+1/d)\|y\|^2$ first with $d=7/10$ on (i) versus (ii)+(iii), then with $d=1/100$ on (ii) versus (iii). Apply $\|D_hf\|^2\ge (1-t)\|D_0f\|^2-(1/t-1)\|(D_h-D_0)f\|^2$ with $t=99/100$. In $\operatorname{Re}D_h+[\lambda/(1-t)]D_h^*D_h$ retain $\lambda D_0^*D_0$. The coefficients of $W$ and $J$ are at least
$$
 a^{-1}-{2\lambda\over t}(1+10/7)(1+1/100)(a-1)^2,\qquad
 1-{2\lambda\over t}(1+7/10)(a-a^{-1}).
$$
The scalar loss is $b/\beta+O_{m,b}(\beta^{-2})$. Since $(1+m)^{-1}\ge1-m$ and $1+m-(1+m)^{-1}\le2m$, the lower limits of the two retained coefficients are at least
$$
 1-\frac{8285}{4851}m,\qquad 1-\frac{4(1+7/10)}{7(99/100)}
 =\frac{13}{693}>\frac1{100}.                                         \tag{4}
$$

For this finite penalty the constrained Wilson–Maxwell coefficient is at least
$$
 12G_4(0)+\frac{2\lambda}{1+2\lambda}
               [b_{\rm pole}-12G_4(0)]
 > b_{\rm pole}-\frac72(b_{\rm pole}-3/2)m .
$$
Indeed the correction integrand is nonnegative and the Fourier symbols obey $D(q)\ge2W(q)$, giving $\lambda D/(W+\lambda D)\ge2\lambda/(1+2\lambda)$ off the origin. Strict Jensen gives $12G_4(0)>3/2$. The [Wilson coefficient enclosure](one_loop_mass.md) gives $26057112/10^7<b_{\rm pole}<21/8$. The product of the first lower bound in (4) and the last constrained coefficient is therefore strictly above $b_{\rm pole}-31123m/3696$, since
$$
 {21\over8}{8285\over4851}+{7\over2}\left({21\over8}-{3\over2}\right)
 ={31123\over3696}.
$$

For any smaller $b$ choose a threshold $b_*$ strictly below the constrained coefficient and $0<w<1-8285m/4851$ such that $w b_*>b$. Retain $w(W+\lambda D_0^*D_0)$ and a fixed extra positive part of $W$. Spend $J/100$ at marked sites, where $J\ge(1000+b)/\beta$. This exceeds $b/\beta$ by a fixed margin in stiffness units because $b<21/8$. On the unmarked complement the box threshold leaves margin $(w b_*-b)/\beta$. The remaining positive fraction of $J$ and both strict margins absorb the scalar error and yield [the two-sided weighted inverse bound (7)](../reviews/massive_maxwell_decay.md) with fixed positive coefficients of $W,J,I/\beta$. In particular the inverse costs $C_{m,b}\beta$ on all fields. The clean increasing time arc has $J=(a-a^{-1})\Pi_-$, giving the projected costs $C_{m,b}\beta$ and $C_{m,b}/(m_N+b/\beta)$.

## Original physical normalization and uniformity

In [the all-spatial-period column proof](all_spatial_periods_gap.md#the-cost-of-prescribed-defective-time-intervals) the pure rectangular rank argument depends only on $\lambda,b_*$, now fixed. For $m_N\to m>0$ every unitary-seam singular value lies between $m/2$ and $9$ eventually. Thus on fields with Wilson defect density at most $\beta^{-1/2}$ the ordinary polynomial approximation of the log Pfaffian gives the same free per-site limit uniformly on the rectangle and the cube. The trace of each fixed contractible path differs in translation average from its flat value by at most its filling constant times $\beta^{-1/4}$. On the remaining fields the uniform per-site Pfaffian bound and the pure half-stiffness estimate apply. These pointwise comparisons give both the marked numerator upper bound and the denominator lower bound on the all-antiperiodic rectangle. The real spatial seams at this positive limiting mass cost $O_m(nN^2e^{-c_mN})$ in log density. The same strict extensive rate therefore gives the joint bad-time-interval estimate there. Lowering a temporal edge slope costs at most $(1000+b)/\beta$, so the adaptive winding proof with $n=2\lceil\sqrt\beta\rceil N^6$ gives $\log(\Lambda_+/\Lambda_-)\ge\log(1+m_N+b/\beta)-o(1/\beta)$ on every spatial period. On a compatible cube the four-dimensional chessboard estimate and the two-block physical time sum give (3) at this fixed $b$ for sequences with this positive limiting mass. [Marked probabilities and original plane sum](../reviews/massive_maxwell_decay.md#the-original-positive-physical-time-sum)

For (1) choose masses approaching the infimum and pass to a subsequence with a limiting mass. At a positive limiting mass take $b$ upwards to $b_{\rm pole}-31123m/3696$ after the lower limit. At limiting mass zero use [the all-spatial-period theorem (1)](all_spatial_periods_gap.md). For (3), along a subsequence tending to positive $m$ use a fixed coefficient between $b(m)$ and $b_{\rm pole}-31123m/3696$; it exceeds the target $b(m_N)$ eventually. Along a subsequence tending to zero use the fixed $b_{\rm pole}-\epsilon/2$ in [the nonnegative mass estimate (8)](../reviews/massive_maxwell_decay.md#the-complete-one-loop-coefficient-for-nonnegative-masses-tending-to-zero). In either case a divergent normalized matrix bound in (3) would contradict the corresponding fixed-coefficient estimate. This proves uniformity on the whole cap.
