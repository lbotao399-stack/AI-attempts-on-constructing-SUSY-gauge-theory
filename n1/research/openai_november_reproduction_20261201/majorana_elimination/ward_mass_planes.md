# A common gauge neighborhood for every bare mass and real plane current

Wilson–Majorana B08.3.3, [Issue 107](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107). Use the electric and magnetic clovers at period $36$, chain 3 of the [matched fields](rhmc_ward_continued_fields.md), origin $27$, and separation $t=12$. The temporal spin boundary is antiperiodic and $\beta=4\log36$. The November [marked normalization](../qcd/MASS_BRIDGE.md) requires the original gauge law and its Majorana partition $Z_m$.

## Current signs on the complete bare cap

For every $|m|\le1/2592$, integrate all fundamental lifts of the measured adjoint field with their Wilson weights. On the real electric–magnetic source plane let $G_\pm$ denote the symmetric part of each measured real ordered current matrix at the indicated spin. Their signatures, written as numbers of positive and negative eigenvalues, obey
$$
\begin{array}{c|ccc}
 &t-1&t&t+1\\\hline
 G_+ &(2,0)&(2,0)&(2,0)\\
 G_- &(1,1)&(1,1)&(0,2)
\end{array}
\qquad
 v^{\mathsf T}G_-(t+1)v\le-\frac{23}{10^8}v^{\mathsf T}v
$$
for every real electric–magnetic column $v$. At the earlier clock the negative-spin electric diagonal satisfies
$$
 -28267689\le 10^{12}G_{-,EE}(t-1)\le-28069125 .
$$
The [three-clock square with total coefficient 237](ward_complete_origins.md) also stays negative, in the interval $[-233153,-232035]/10^{12}$ after this coefficient normalization. These bounds include the single measured representative too. The [exact replay](check_ward_mass_planes.py) encloses the six determinants. At the last negative-spin clock its determinant is at least $357138/10^{17}$ and its negative trace is at most $15279419/10^{12}$. Their quotient exceeds $23/10^8$.

## Mass interpolation of the original resolvent

At $m=j/10368$, $j=-4,\ldots,4$, use real ordered entries from the [negative endpoint](ward_thermal_planes36.json.xz) and [two completed seven-core jobs](ward_mass_planes36.json.xz). All nine records use the same field digest, origin, four full solves and four electric solves. For the eight new masses the solver passes the outward interval quotient of the integer $j$ by $10368$ to the residual certificate. The real ordered entries reconstruct the three direct channels in the [solver replay](check_ward_thermal_planes.py).

Let $g$ be the certified spatial floor in those records, so $\operatorname{Re}D_0\ge gI$ and $(g-1/2592)^{-1}<78$. For nodes $s_i=i/10368$, put $D(m)=\prod_i(2g+m+s_i)$ and let $L_i$ be the Lagrange cardinal polynomials at those nine nodes. Products here are over the nine interpolation nodes. The difference between $(D_0+m)^{-1}$ and its rational interpolant with node weights $L_i(m)D(s_i)/D(m)$ equals
$$
 (D_0+m)^{-1}\prod_i\frac{m-s_i}{2g+m+s_i}
 \prod_i\big[I-2(g+s_i)(D_0+s_i)^{-1}\big].
$$
For a scalar eigenvalue variable $z$ the identity follows by clearing denominators, or by interpolating $D(m)/(z+m)$ and taking its remainder $D(-z)$. The resulting rational identity applies to $D_0$ by multiplying commuting invertible factors. Each operator in the last product is a contraction. Indeed for $T=D_0+s_i$ and $c=g+s_i$, the difference $T^*T-(T-2cI)^*(T-2cI)=4c(\operatorname{Re}T-cI)$ is positive semidefinite. The two spin columns and the two plane endpoint norms at most six give an absolute entry error at most
$$
 \frac{72}{g+m}\prod_i\frac{|m-s_i|}{2g+m+s_i}.
$$
The packet retains the compiled solver sources and both worker scripts. The same bound applies to a real linear combination with sum of absolute coefficients at most one. On each cell between nodes the replay expands the interpolant numerator and its positive denominator in the same degree-nine Bernstein basis. Bounds on their coefficient ratios enclose the function since its normalized denominator weights are nonnegative and sum to one. The probability of a Wilson center defect is bounded by the [same field price](rhmc_ward_continued_fields.md#computations) throughout the cap. Widen by twice that probability times $72\cdot78$ once after interpolation.

## Both parts of the unrestricted gauge integral

Let $r=2^{-47}$ and $V=36^4$. Hold the temporal origin fixed and allow the original links to vary throughout a product of fundamental operator-norm balls of radius $r$ about the measured representative in spanning-tree gauge. The signed Pfaffian $p_m$ is positive and at least $79^{-6V}$ on this ball for every mass in the cap. In fact $\operatorname{Re}D_m\ge(g-1/2592-16r)I>I/79$ and positive-mass continuation fixes its orientation. The original Wilson shifts have norm one in each direction, giving $\|D_m\|\le |4+m|+4<9$ and $0<Z_m\le9^{6V}$.

Each of the ordered matrix entries changes by at most $2(2\cdot24\cdot6\cdot79+36\cdot79^2\cdot16)r<2^{23}r$, by the [clover and resolvent estimate](positive_diagonal_ward_sign.md#both-signs-in-the-unrestricted-gauge-integral). For $v^{\mathsf T}v=1$ the sum of the absolute coefficients of $v v^{\mathsf T}$ is at most two. Consequently $F=v^{\mathsf T}G_-(t+1)v\le -23/10^8+2^{-23}$ on the same ball for every such $v$ and every allowed mass. Here $F$ on a single gauge field uses its actual fundamental clovers.

The sum of lower half-trace readings in units of $1/65536$ on this field is $625112001831$, with per-face error $1/250$. A nearby plaquette trace changes by at most $4r$ in half-trace units. The Wilson action $E$ therefore satisfies
$$
 E/V\le6-\frac{625112001831}{65536V}+\frac6{250}+24r<\frac7{20}.
$$
Each independent Haar ball in tree gauge has probability at least $r^3/24$. Writing $[x]_+=\max(x,0)$ and $[x]_-=\max(-x,0)$, it follows for either sign that
$$
 \frac1{Z_m}\int e^{-\beta E(U)}[p_m(U)F(U)]_\pm\,dU
 \ge \left(\frac{23}{10^8}-2^{-23}\right)
       711^{-6V}\,36^{-7V/5}\left(\frac{r^3}{24}\right)^{3V+1}.
$$
The ball supplies the negative part. Positivity of the [physical diagonal current](positive_diagonal_ward_sign.md) bounds the positive part below by the negative part. This is a uniform bound on cancellation in a one-history current at period 36. The negative-side existence condition for the integrated two-history numerator remains open.

Li Botao, human operator. OpenAI Codex calculation. Internal OpenAI Codex reviewer scope_review checked the solver mass windows, independently reproduced the all-mass square by polynomial and rational interpolation, and checked the link-ball resolvent estimate.
