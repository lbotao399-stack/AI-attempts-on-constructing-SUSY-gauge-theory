# A cutoff-independent response of the tuned bare Wilson coupling

For each simple October group and each positive input penalty one can select a funded campaign for which the following limit exists on the entire retained coarse-coupling interval. Fix one period and one coarse target $c_*$ in that interval. Write $\beta_N(c)$ for the actual bare inverse coupling at cutoff $N$ tuned to coarse target $c$. Then

$$
\lim_{N\to\infty}\big[\beta_N(c)-\beta_N(c_*)\big]
$$

exists in $C^1$ of the closed interval, with derivative bounded above and bounded strictly away from zero. The centered functions and all their complex derivatives converge locally uniformly on an open neighborhood of the interval. The bounds below are independent of period and cutoff. The limit is taken at each fixed period. The selection uses the published numerical input to the October run selector. It supplies a witness at the same input penalty. [Run selection](OctoberSelection.lean) · [Finite shooting equations](wilson_bare_shooting_derivative.md)

**A summable choice of scalar allowances.** At reference inverse coupling $x>3$ and stage $C$, October uses the allowance $2\,\mathrm{chores}(G,C,1,x)/\mathrm{plain.t}(x)^2$ at unit amplitude. Its threshold is at least $x^{-1/2}$. The estimate before the last relaxation in the source's proof of `Muse.trade` gives

$$
0\le \frac{2\,\mathrm{chores}(G,C,1,x)}{\mathrm{plain.t}(x)^2}
\le 2\,\mathrm{Time.credit}(G,C)x^{-1/10}
\le x^{-1/16}
$$

as soon as $2\,\mathrm{Time.credit}(G,C)\le x^{3/80}$. At each schedule stage there are at most two possible transitions. Apply the published monotone finite-prefix maximum to their entrance thresholds, retaining the previous entrance requests. This gives an `EventuallyPaid` request on the levels, before the run and its campaign amplitude are chosen. The original selector then returns a funded run, its pillars and its attached component recipe with this additional bound at every level. [Lean proof of the stage estimate and funded selection](OctoberSummableShooting.lean) · [Compiler receipt](summable_shooting_replay.json) · [October stage estimate](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/FullVolume/Gain/Quotes.lean#L34-L75) · [Numerical request](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/R2I/Campaign/Clock.lean#L35-L39)

Let $v$ be the selected campaign amplitude and $\widehat\beta_i$ its reference inverse coupling at level $i$. The allowance $\mathrm{stow}_i$ is linear in $v$. The positive scale $\mathrm{brace}_i=\widehat\beta_i^{31/32}$ is nondecreasing. Write $a=G.\mathrm{slopeConstant}\log 2>0$. Each block size is at least two, so $\widehat\beta_{i+1}\ge\widehat\beta_i+a$. For the relative scalar changes put $t_i=40\,\mathrm{stow}_i/(17\,\mathrm{brace}_{i+1})$. The original account through $i+1$ and the additional purchase give

$$
0\le t_i\le\frac5{272},\qquad
t_i\le\frac{40|v|}{17}\widehat\beta_i^{-33/32},\qquad
\sum_{\substack{i\ge k\\\mathrm{RG\ steps}}}t_i
\le \frac{40|v|}{17}\left(\widehat\beta_k^{-33/32}
+\frac{32}{a}\widehat\beta_k^{-1/32}\right).
$$

The final inequality bounds the terms after the first by the integral of $(\widehat\beta_k+a x)^{-33/32}$ from zero to infinity. Denote the displayed upper bound by $H_k$. It decreases to zero. [Funded clock increments](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Push/PRICE_COMPILER/Basic.lean#L177-L183) · [Allowance and partial sums](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/FullVolume/Gain/Motion.lean#L42-L49)

**Two-sided transport.** Compare the successful histories for two real coarse targets. At level $i$ let $\Delta\beta_i$ be their inverse-coupling difference and $\mathrm{jar}_i$ their activity difference in October's anchored norm. At the bare end $N$ the terminal estimate and the square-root coordinate identity imply
$(17/10)\mathrm{brace}_N\|\mathrm{jar}_N\|\le |\Delta\beta_N|/16$.
Suppose $(17/10)\mathrm{brace}_{i+1}\|\mathrm{jar}_{i+1}\|\le |\Delta\beta_{i+1}|$. Both square-root factors in the scalar identity are at least $17/20$, so the input pose difference has norm at most $10|\Delta\beta_{i+1}|/(17\,\mathrm{brace}_{i+1})$. The scalar and activity inequalities at step $i$ give

$$
|\Delta\beta_i-\Delta\beta_{i+1}|\le t_i|\Delta\beta_{i+1}|,\qquad
\frac{17}{10}\mathrm{brace}_i\|\mathrm{jar}_i\|
\le \frac1{16}|\Delta\beta_{i+1}|
\le |\Delta\beta_i|.
$$

The last inequality uses $1-t_i\ge267/272>1/16$. Descending induction proves the two bounds through $i=0$. Every nonzero difference preserves its sign, and $\Delta\beta_0$ is the imposed coarse-target difference. For every level $j\le N$ the secant and, by finite-cutoff analyticity, the derivative with respect to $c$ both lie between

$$
\prod_{\substack{0\le i<j\\\mathrm{RG\ steps}}}(1+t_i)^{-1}
\quad\text{and}\quad
\prod_{\substack{0\le i<j\\\mathrm{RG\ steps}}}(1-t_i)^{-1}.
$$

These product bounds apply to every funded campaign. On the campaign selected above they give the uniform interval $[e^{-H_0},e^{272H_0/267}]$, since $\log(1+t)\le t$ and $-\log(1-t)\le272t/267$ for $0\le t\le5/272$. [Local comparison and terminal input](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/FullVolume/Gain/Cannon.lean#L63-L89)

**Ultraviolet limit.** Write $\beta_i^{(N)}(c)$ for the inverse coupling at retained level $i$ in the successful trial with cutoff $N$. Passing the scalar difference inequality to the derivative and summing yields, uniformly on the interval,

$$
\left|\frac{d\beta_N}{dc}-\frac{d\beta_k^{(N)}}{dc}\right|
\le e^{272H_0/267}H_k\qquad(0\le k\le N).
$$

At fixed period and $k$, the funded hypotheses `locrian` and `wild` give `Winter.convergence`. The fixed-level analytic continuation therefore gives convergence of $d\beta_k^{(N)}/dc$ uniformly on the closed coarse interval. For two cutoffs at least $k$, the difference of the bare derivatives is bounded by the fixed-level difference plus $2e^{272H_0/267}H_k$. First let both cutoffs tend to infinity and then let $k$ tend to infinity. The bare derivatives are uniformly Cauchy. Integrating from $c_*$ proves the claimed $C^1$ limit and preserves both strict derivative bounds. This argument compares bare inverse couplings at the same period and cutoff before removing that cutoff. [Fixed-level convergence](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/FullVolume/Glide/Vac.lean#L39-L75) · [Analytic continuation over the coarse interval](wilson_inverse_trajectory_disk.md)

**Holomorphic limit of the centered bare coupling.** Let $I$ be the retained real coarse interval and let $R=(3/5)\mathrm{brace}_0$ in the original coarse-target units. For the selected campaign and each fixed period the centered bare functions converge locally uniformly, together with every complex derivative, on the whole open set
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

Set $\rho_i=24\,\mathrm{stow}_i/(5\,\mathrm{brace}_{i+1})=(51/25)t_i\le3/80$. The terminal bound gives $(5/3)\mathrm{brace}_N\|y_N\|\le\|d_N\|$. If this inequality holds at $i+1$, the square-root bound implies $M_{i+1}\le\|d_{i+1}\|/[(5/3)\mathrm{brace}_{i+1}]$. Consequently
$$
 \|d_i-d_{i+1}\|\le\rho_i\|d_{i+1}\|,\quad
 \|d_i\|\ge(1-\rho_i)\|d_{i+1}\|,\quad
 (5/3)\mathrm{brace}_i\|y_i\|\le\|d_{i+1}\|/16\le\|d_i\|.
$$
Descending induction and $-\log(1-\rho_i)\le(80/77)\rho_i$ yield
$$
 \|d_N\|\le R\prod_{\substack{0\le i<N\\\mathrm{RG\ steps}}}(1-\rho_i)^{-1}
           \le R M,\qquad M=\exp[(816/385)H_0].
$$
This is a coefficient bound uniform in the real center, period and cutoff. On the closed disk $|z-c|\le R$, absolute evaluation now gives $|\beta_N(z)-\beta_N(c)|\le RM$. The real derivative bound adds at most $e^{272H_0/267}|I|$ when the center is changed from $c$ to $c_*$. The centered functions are holomorphic and locally bounded on the entire open union of these disks. Montel's theorem gives a locally uniformly convergent subsequence of every subsequence. The limits coincide on $I$ by the centered real convergence already proved. The identity theorem on the connected union therefore gives convergence of the whole sequence. Cauchy's integral formula gives locally uniform convergence of every complex derivative.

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
