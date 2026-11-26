# Independent check of the flat October Bloch crossover

Independent AI scope review by OpenAI Codex. For $-1/2592\le m\le0$, the flat-input conditional mean of $\operatorname{Re}L_2$ exceeds $I/72$ for $z\ge339/100$ and $I/64$ for $z\ge91/25$. I reran the [rational comparisons](sharp_flat_crossover.py) and checked the three momentum regions against the [original cell and Bloch proof](flat_threshold.md). At $m=-1/2592$ the charged sector of the PR 167 thermal field also admits the strengthened upper witness below.

Let $p\in[-\pi/3,\pi/3]^4$ denote the central intermediate alias. In each coordinate the absolute principal representative of any intermediate alias is at least $|p_\mu|$. Every fine alias of that representative has absolute value at least $|p_\mu|/3$. By monotonicity of the cosine loss on $[0,\pi]$, the fine Hermitian part is therefore bounded below by
$$
a=m+\sum_{\substack{\mu\in\{0,1,2,3\}\\\mathrm{coordinate\ directions}}}(1-\cos(p_\mu/3))
\ \ge\ m+|p|^2/19 .
$$
Indeed the quartic Taylor bound gives coefficient $1/18-(\pi/3)^2/1944>1/19$. For $a>0$, the flat row is a coisometry and
$$
\min_x\{a\|x\|^2+\|Q_1x-\sqrt3 y\|^2\}
=\frac{3a}{1+a}\|y\|^2 .
$$
Evaluating the same form at the actual first Schur lift gives this lower bound on $\operatorname{Re}D_1$. For $|p|\ge1/3$ it holds for every alias; at $|p|=1/3$ the margins above the two targets are bounded below by $8587/3565224$ and $2131/3169088$, respectively.

For $|p|\le9/100$ use the original central bound $-3/2591$. For $9/100\le|p|\le1/3$ the central value $-1/2592+(9/100)^2/19$ is positive and the preceding square applies. If $|p|\le R\le1/3$, each noncentral intermediate alias has a coordinate at least $2\pi/3-R$ in absolute value. All its fine aliases have the corresponding coordinate at least $(2\pi/3-R)/3$. Replacing $\pi$ by $314/100$ at this lower endpoint precedes applying the quartic cosine inequality. This gives the positive high-block bound $h$ used in the checker after subtracting the respective target.

For $u(v)=e^{iv\cdot p}/9$ let $M=M(q)$ be the physical mean cell Gram, with $q=I_3(z)/I_1(z)$. The original row sums give $\langle u,Mu\rangle\ge A(q)-|p|^2 C(q)/2$ and $\|Mu\|^2\le N(q)$. Each of the three polynomials has nonnegative coefficients. If the adjacent rational endpoints give a positive lower enclosure $E$ of the expectation, the high-row coupling satisfies
$$
\|(I-uu^*)Mu\|^2=\|Mu\|^2-\langle u,Mu\rangle^2
\le N(q_{\rm upper})-E^2 .
$$
Eliminating the high block costs at most this last expression divided by $h$. On the $1/1000$ intervals up to $9/20$, the smaller of the two radial Schur margins exceeds $1/16000$ at target $1/72$ and $1/1700$ at target $1/64$. The lower Bessel enclosures at the proposed stiffnesses exceed $283/1000$ and $308/1000$. The folded single-edge law makes $q$ increasing, so there is no uncovered interval below the rank-one estimate.

For $q\ge9/20$ the coherent mean row has squared norm $T=[(1+2q^2)/3]^4$ and squared central overlap at least $w=[(1+2(17/18)q)/3]^8$. Its scalar gain is bounded below by $[1/w+(T/w-1)/h]^{-1}$. The sign of $(T/w)'$ is the sign of $q-17/18$, and $T(1)/w(1)<T(9/20)/w(9/20)$. Thus the denominator is bounded above by its value at $9/20$. This uses Jensen's positive Gram order on the original cell distribution. The conclusion covers the continuous zone and hence each allowed color and thermal twist.

### Charged upper witness

On the charged constant mode $u(v)=1/9$ in the specified PR 167 field, $\operatorname{Re}D_1u=fu$ with $f=-3/2591$ at $m=-1/2592$. The original trial has value $f+A(q)$. The series upper bound $q(333/100)<13859/50000$ gives a value below $1/72$. This proves the full claimed lower-stiffness interval by monotonicity of $A$.

The following additional interval uses two trial components. Let $t=1/72$, $v=(I-uu^*)Mu$, and consider $333/100\le z\le1669/500$. Direct positive Bessel series bound $q$ between $l=277179/10^6$ and $b=55599/200000$. The largest of the five row sums at $b$ is smaller than $1/10$, so $\|M\|<1/10$. Also $\operatorname{Re}D_1\le3I$ since $\operatorname{Re}L_1^{-1}\ge0$. At $p=0$ every row sum is real and $\|v\|^2=N(q)-A(q)^2$ exactly. For $H=\operatorname{Re}D_1+M$ this gives
$$
\begin{aligned}
\left\langle u-\frac{v}{31/10-t},(H-tI)
\left(u-\frac{v}{31/10-t}\right)\right\rangle
&\le f+A(b)-t-\frac{N(l)-A(b)^2}{31/10-t}
<-10^{-6}.
\end{aligned}
$$
The last strict rational inequality uses the same five shell polynomials as the checker. Thus at this mass the lowest eigenvalue lies below $1/72$ through $z=1669/500$. These tests concern the conditional mean at flat fine input, before diagonalization. The upper witness requires the allowed charged constant mode.
