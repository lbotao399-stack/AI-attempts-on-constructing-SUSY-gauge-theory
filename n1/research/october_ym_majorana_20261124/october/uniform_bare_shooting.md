# A cutoff-independent response of the tuned bare Wilson coupling

Fix the submitted October Wilson run `Independent.fundedRun` for a simple group and a positive input penalty, with its campaign from `constructionRun`. The following limit exists on its entire retained coarse-coupling interval. Fix one period and one coarse target $c_*$ in that interval. Write $\beta_N(c)$ for the actual bare inverse coupling at cutoff $N$ tuned to coarse target $c$. Then

$$
\lim_{N\to\infty}\big[\beta_N(c)-\beta_N(c_*)\big]
$$

exists in $C^1$ of the closed interval, with derivative bounded above and bounded strictly away from zero. The centered functions and all their complex derivatives converge locally uniformly on an open neighborhood of the interval. The bounds below are independent of period and cutoff. The limit is taken at each fixed period. The finite transport estimates hold for every October campaign. Fixed-level cutoff convergence uses the funded campaign’s `Winter` theorem. [Original run](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Independent/ConstructionRun.lean#L13-L31) · [Finite shooting equations](wilson_bare_shooting_derivative.md)

**The scalar allowance of the original run.** At level $i$ put $x=\widehat\beta_i>1$, the calendar’s reference inverse coupling. Write $C$ for the actual stage and $v$ for the campaign amplitude `T.pay`. Its positivity and the original inequality $2v\le1/128$ give $0<v\le1/256$. The stage price is fixed by the nonnegative reset constant $\mathrm{Time.base}(G,C)$. The clock uses the monitor $\mathrm{plain.P}(x)=\exp[(\log\log x)^2]$ and threshold $x^{-1/2}\mathrm{plain.P}(x)$. Substituting them into the original nonnegative scalar allowance gives the identity
$$
\begin{aligned}
\mathrm{Time.credit}(G,C)&=\frac{1}{64(1+\mathrm{Time.base}(G,C))}\le\frac1{64},\\
\mathrm{stow}_i&=
\frac{2v\,\mathrm{Time.credit}(G,C)\,(x^{-1/2})^{11/5}}
     {(x^{-1/2}\mathrm{plain.P}(x))^2}
= \frac{2v\,\mathrm{Time.credit}(G,C)}{\mathrm{plain.P}(x)^2}x^{-1/10}
\le\frac{v}{32}x^{-1/10}.
\end{aligned}
$$
The identity and its bound hold on any original calendar with nonnegative amplitude. [Reset credit](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/AnalyticBridge/VERIFIED_RESET_STEP/Tables.lean#L32-L48) · [Calendar threshold](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/SCHEDULE/Calling.lean#L21-L31) · [Campaign amplitude](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/FullVolume/Stage/Crests.lean#L20-L27)

The scale $\mathrm{brace}_i=\widehat\beta_i^{31/32}$ is nondecreasing. Write $a=G.\mathrm{slopeConstant}\log 2>0$. Each block size is at least two, hence $\widehat\beta_{i+1}\ge\widehat\beta_i+a$. For $t_i=40\,\mathrm{stow}_i/(17\,\mathrm{brace}_{i+1})$, the source’s relative allowance at step $i$, the preceding bound gives
$$
0\le t_i\le\frac{5v}{68}\widehat\beta_i^{-171/160}
\le\frac5{17408},\qquad
\sum_{\substack{i\ge k\\\mathrm{RG\ steps}}}t_i
\le\frac{5v}{68}\left(\widehat\beta_k^{-171/160}
+\frac{160}{11a}\widehat\beta_k^{-11/160}\right).
$$
Here $1/10+31/32=171/160$. The sum after its first term is bounded by the integral of $(\widehat\beta_k+au)^{-171/160}$ from zero to infinity times $5v/68$. Write $H_k$ for the displayed tail bound. Then $H_k$ decreases to zero, independently of period and cutoff. Lean checks the original charge identity, the relative bound, its summability, the campaign amplitude, and the specialization to the published funded run. [Lean proof](OctoberActualShooting.lean) · [Compiler receipt](actual_shooting_replay.json) · [Clock increments](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Push/PRICE_COMPILER/Basic.lean#L178-L183)

**Two-sided transport.** Compare the successful histories for two real coarse targets. At level $i$ let $\Delta\beta_i$ be their inverse-coupling difference and $\mathrm{jar}_i$ their activity difference in October's anchored norm. At the bare end $N$ the terminal estimate and the square-root coordinate identity imply
$(17/10)\mathrm{brace}_N\|\mathrm{jar}_N\|\le |\Delta\beta_N|/16$.
Suppose $(17/10)\mathrm{brace}_{i+1}\|\mathrm{jar}_{i+1}\|\le |\Delta\beta_{i+1}|$. Both square-root factors in the scalar identity are at least $17/20$, so the input pose difference has norm at most $10|\Delta\beta_{i+1}|/(17\,\mathrm{brace}_{i+1})$. The scalar and activity inequalities at step $i$ give

$$
|\Delta\beta_i-\Delta\beta_{i+1}|\le t_i|\Delta\beta_{i+1}|,\qquad
\frac{17}{10}\mathrm{brace}_i\|\mathrm{jar}_i\|
\le \frac1{16}|\Delta\beta_{i+1}|
\le |\Delta\beta_i|.
$$

The last inequality uses $1-t_i\ge17403/17408>1/16$. Descending induction proves the two bounds through $i=0$. Every nonzero difference preserves its sign, and $\Delta\beta_0$ is the imposed coarse-target difference. For every level $j\le N$ the secant and, by finite-cutoff analyticity, the derivative with respect to $c$ both lie between

$$
\prod_{\substack{0\le i<j\\\mathrm{RG\ steps}}}(1+t_i)^{-1}
\quad\text{and}\quad
\prod_{\substack{0\le i<j\\\mathrm{RG\ steps}}}(1-t_i)^{-1}.
$$

These product bounds give the uniform interval $[e^{-H_0},e^{17408H_0/17403}]$, since $\log(1+t)\le t$ and $-\log(1-t)\le17408t/17403$ for $0\le t\le5/17408$. [Local comparison and terminal input](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/FullVolume/Gain/Cannon.lean#L63-L89)

**Ultraviolet limit.** Write $\beta_i^{(N)}(c)$ for the inverse coupling at retained level $i$ in the successful trial with cutoff $N$. Passing the scalar difference inequality to the derivative and summing yields, uniformly on the interval,

$$
\left|\frac{d\beta_N}{dc}-\frac{d\beta_k^{(N)}}{dc}\right|
\le e^{17408H_0/17403}H_k\qquad(0\le k\le N).
$$

At fixed period and $k$, the funded hypotheses `locrian` and `wild` give `Winter.convergence`. The fixed-level analytic continuation therefore gives convergence of $d\beta_k^{(N)}/dc$ uniformly on the closed coarse interval. For two cutoffs at least $k$, the difference of the bare derivatives is bounded by the fixed-level difference plus $2e^{17408H_0/17403}H_k$. At fixed $k$ take the upper limit as both cutoffs tend to infinity. Then let $k$ tend to infinity. The bare derivatives are uniformly Cauchy. Integrating from $c_*$ proves the claimed $C^1$ limit and preserves both strict derivative bounds. This argument compares bare inverse couplings at the same period and cutoff before removing that cutoff. [Fixed-level convergence](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/FullVolume/Glide/Vac.lean#L39-L75) · [Analytic continuation over the coarse interval](wilson_inverse_trajectory_disk.md)

**Holomorphic limit of the centered bare coupling.** Let $I$ be the retained real coarse interval and let $R=(3/5)\mathrm{brace}_0$ in the original coarse-target units. For the original funded run at each fixed period the centered bare functions converge locally uniformly, together with every complex derivative, on the whole open set
$$
                  \{z\in\mathbb C:\operatorname{dist}(z,I)<R\}.
$$

Fix a real center $c\in I$. Use its successful trial $p$ and the original absolutely summable real Taylor coefficients in the dimensionless variable $s=(z-c)/R$. Write $x_i,y_i$ for its square-root and activity displacement series. Their maximum coefficient norm $M_i=\max(\|x_i\|,\|y_i\|)$ is at most $3/8$ at every level by the enlarged inverse estimate. Define the scalar displacement series $d_i$ by the exact square-root reading. Its constant term is zero and its value at $s$ is $\beta_i^{(N)}(c+Rs)-\beta_i^{(N)}(c)$. Its coefficient norm satisfies
$$
\begin{aligned}
 d_i&=\mathrm{brace}_i(2p.\mathrm{due}_i x_i+\mathrm{widthB}_i x_i^2),\qquad d_0=R s,\\
 \|d_i\|&\ge \mathrm{brace}_i(17/10-(3/8)/128)\|x_i\|
          \ge (5/3)\mathrm{brace}_i\|x_i\|.
\end{aligned}
$$
Here multiplication of Taylor series is the source convolution, with $\|x_i^2\|\le\|x_i\|^2$. A pulse of coefficient cost $h$ at input norm $q<1$ gives at most $h q/(1-q)$ by summing its positive degrees. At an interior step the paired input norm is at most $2M_{i+1}\le3/4$. The activity pulse costs $1/128$ and the scalar pulse costs $\mathrm{stow}_i$. The exact inverse equations give
$$
 \|y_i\|\le M_{i+1}/16,\qquad
 \|d_i-d_{i+1}\|\le 8\,\mathrm{stow}_i M_{i+1}.
$$
At the bare end the single input has norm $\|x_N\|\le3/8$, so $\|y_N\|\le\|x_N\|/[128(1-3/8)]=\|x_N\|/80$. [Source coefficient multiplication](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/FullVolume/Amp/Bright.lean#L33-L54) · [Finite inverse equations](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/FullVolume/Amp/Shelf.lean#L62-L78) · [Disk and coefficient bounds](wilson_inverse_trajectory_disk.md)

Set $\rho_i=24\,\mathrm{stow}_i/(5\,\mathrm{brace}_{i+1})=(51/25)t_i\le3/5120$. The terminal bound gives $(5/3)\mathrm{brace}_N\|y_N\|\le\|d_N\|$. If this inequality holds at $i+1$, the square-root bound implies $M_{i+1}\le\|d_{i+1}\|/[(5/3)\mathrm{brace}_{i+1}]$. Consequently
$$
 \|d_i-d_{i+1}\|\le\rho_i\|d_{i+1}\|,\quad
 \|d_i\|\ge(1-\rho_i)\|d_{i+1}\|,\quad
 (5/3)\mathrm{brace}_i\|y_i\|\le\|d_{i+1}\|/16\le\|d_i\|.
$$
Descending induction and $-\log(1-\rho_i)\le(5120/5117)\rho_i$ yield
$$
 \|d_N\|\le R\prod_{\substack{0\le i<N\\\mathrm{RG\ steps}}}(1-\rho_i)^{-1}
           \le R M,\qquad M=\exp[(51/25)(5120/5117)H_0].
$$
This is a coefficient bound uniform in the real center, period and cutoff. On the closed disk $|z-c|\le R$, absolute evaluation now gives $|\beta_N(z)-\beta_N(c)|\le RM$. The real derivative bound adds at most $e^{17408H_0/17403}|I|$ when the center is changed from $c$ to $c_*$. The centered functions are holomorphic and locally bounded on the entire open union of these disks. Montel's theorem gives a locally uniformly convergent subsequence of every subsequence. The limits coincide on $I$ by the centered real convergence already proved. The identity theorem on the connected union therefore gives convergence of the whole sequence. Cauchy's integral formula gives locally uniform convergence of every complex derivative.

**Uniform injectivity near the real interval.** Put $L=e^{-H_0}$, the real lower derivative bound. Both each finite centered map and its fixed-period holomorphic limit are injective on
$$
         \{z:\operatorname{dist}(z,I)<R\min(1/2,L/(4M))\}.
$$
Indeed write the Taylor expansion about a closest point $c\in I$ as $\beta_N(c+Rs)-\beta_N(c)=\sum_{\substack{n\ge1\\\mathrm{Taylor\ degrees}}}a_n s^n$. Its coefficients obey $\sum_{\substack{n\ge1\\\mathrm{Taylor\ degrees}}}|a_n|\le RM$. For $x=|z-c|/R\le1/2$, one has $n x^{n-1}\le2x$ for $n\ge2$ and $n x^{n-1}\le1$ for $n\ge1$. Differentiating with respect to the original variable $z$ gives
$$
       |\beta_N'(z)-\beta_N'(c)|\le2Mx,\qquad |\beta_N'(z)|\le M .
$$
Throughout the smaller set $\operatorname{Re}\beta_N'(z)\ge L/2$. The same inequalities hold for the limiting derivative. The smaller set is convex. For either the finite or limiting centered map $F$, integration of $F'$ on the straight segment between two of its arguments gives
$$
             (L/2)|z'-z|\le |F(z')-F(z)|\le M|z'-z|.
$$

**Complex response in the defining $SU(2)$ representation.** In the notation above, the series $d_i$ obey

$$
\|d_N-Rs\|\le
R\sum_{\substack{0\le i<N\\\mathrm{RG\ steps}}}\rho_i
\prod_{\substack{0\le j\le i\\\mathrm{RG\ steps}}}(1-\rho_j)^{-1}
=R\left[\prod_{\substack{0\le i<N\\\mathrm{RG\ steps}}}(1-\rho_i)^{-1}-1\right]
\le R(M-1).
$$

Indeed $d_0=Rs$, $\|d_{i+1}-d_i\|\le\rho_i\|d_{i+1}\|$, and $\|d_{i+1}\|\le R\prod_{j\le i}(1-\rho_j)^{-1}$, with the same RG steps as above. The equality telescopes consecutive partial products. For $|s|\le1/2$, every positive Taylor degree $n$ satisfies $n|s|^{n-1}\le n2^{1-n}\le1$. Differentiating with respect to $z=c+Rs$ therefore gives $|\beta_N'(z)-1|\le M-1$ throughout $\operatorname{dist}(z,I)\le R/2$.

At each reference inverse coupling $x=\widehat\beta_i$, the original climate inequality gives $128x^{-7/256}\le x^{-2/256}$. Hence $x\ge2^{1792/5}$ and $x^{-171/160}\le x^{-11/160}\le2^{-616/25}<2^{-24}$. The defining representation has $G.\mathrm{casimir}=8$. Since $\log2=\int_1^2du/u>1/2$ and $\pi<4$,

$$
a=\frac{11\log2}{3\pi^2}>\frac{11}{96},\qquad
H_0<\frac{5}{17408}\left(1+\frac{15360}{121}\right)2^{-24}
=\frac{77405}{2106368}\,2^{-24}<2^{-28}.
$$

Here $0\le t_i\le5/17408$ and $\rho_i=(51/25)t_i\le3/5120$ give $M=\exp[(3072/1505)H_0]$. Using $3072/1505<3$ and $e^u-1\le u/(1-u)$ for $0\le u<1$ yields $M-1<3/(2^{28}-3)<2^{-26}$. The limit inherits the derivative bound by local uniform convergence. The closed half-radius neighborhood of the real interval is convex, so integration along each segment gives, for every finite centered map and its fixed-period limit $F$,

$$
|F'(z)-1|<2^{-26},\qquad
(1-2^{-26})|z'-z|\le |F(z')-F(z)|
\le(1+2^{-26})|z'-z|
\quad\bigl(\operatorname{dist}(z,I),\operatorname{dist}(z',I)\le R/2\bigr).
$$

[October climate](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/FullVolume/Table/Atlas.lean#L17-L35) · [Slope normalization](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Gauge/Colors.lean#L184) · [Defining-representation Casimir](SU2Dimension.lean)
