# Transport of the hot-to-cold vacuum odds between the two masses

Issue 149, Wilson–Majorana B08.3. Input [common prior](running_mixture.md) at commit 978d75d. Li Botao, human operator. OpenAI Codex, calculation. Take the two period-45, 48-sweep gauge orbits and their open link-chord tubes of radius $2^{-70}$. Write $a=3/(25\log45)$ for the positive test mass. For either start let $Z_\pm$ be the Wilson–Majorana vacuum integrated on its tube at mass $\pm a$. The same nonnegative mass-independent observation can weight both integrals, provided its mass is positive and finite. This includes observations of the entire output of any applicable October gauge kernel.

On **each individual tube**, changing the mass from $-a$ to $+a$ changes the probability of any event by less than $9/10^{12}$. This also holds for the history and output conditional on any such observation. The unnormalized hot-to-cold odds can still change substantially between the masses. For their logarithmic change, a 14-node quadrature on the two anchor Wilson matrices has total deterministic error below $404/10^9$, apart from numerical error in evaluating the matrix traces themselves.

## Vacuum transport on each orbit

The original Wilson operator is $D_m=D_0+mI$, of dimension $n=12\cdot45^4=49\,207\,500$. Write $g$ for the recorded lower bound of $\operatorname{Re}D_0$ on the anchor. The cold and hot values in the [direct archive](running_time_orbits.md) are respectively the binary numbers stored as `0x1.cd8c666666665p-5` and `0x1.e55ccccccccccp-5`. Both exceed $a$. The oriented Pfaffian is positive throughout the interval and on both tubes. Its derivative follows from its determinant square. Hence for the anchor field $U$,
$$
 \log\frac{\operatorname{Pf}(CD_a(U))}{\operatorname{Pf}(CD_{-a}(U))}
 =\frac12\int_{-a}^a\operatorname{Re}\operatorname{Tr}D_m(U)^{-1}\,dm .
$$
Gauge transformations and translations, including transport of the antiperiodic seam, preserve the trace. Inside the tube a matched representative changes $D_m$ by operator norm at most $8\cdot2^{-70}$. The resolvent identity bounds the change of the displayed logarithm by
$$
 \frac{na\,8\cdot2^{-70}}{(g-a)(g-a-8\cdot2^{-70})}.
$$
Call this bound $\epsilon$ for the start in question. Each bound is below $18/10^{12}$ and their sum is below $31/10^{12}$. The ratio $Z_+/Z_-$ is a weighted mean of the fieldwise Pfaffian ratio under the negative-mass measure, including the same Wilson weight and the same observation likelihood. Thus its logarithm has the identical anchor error. The comparison holds pointwise after an October push by order preservation, and iterates at every applicable step. The source of the [two Lean declarations](../OctoberVacuumOdds.lean) imports the published kernel directly. The [clean and release builds](../vacuum_odds_receipt.json) produced identical objects. Period 45 is the finite Ward experiment. The fitted calendar's larger minimum period still applies to statements about its particular histories.

For any event of conditional probabilities $p$ and $q$ at positive and negative mass, respectively, the two ratios of mean Pfaffian changes on that event and its complement differ by a factor at most $e^{2\epsilon}$ in either direction. Therefore $p/(1-p)\le e^{2\epsilon}q/(1-q)$ and conversely. Maximizing $e^{2\epsilon}q/(1-q+e^{2\epsilon}q)-q$ over $0\le q\le1$ gives $\tanh(\epsilon/2)<\epsilon/2$. Events of probability zero or one have the same probability at both masses by positivity. This proves the event bound also for the joint law of the fine field and any mass-independent history after the stated conditioning. Its use for individual Ward readouts must retain their explicit mass dependence.

## The trace calculation deciding the common-prior test

Use the $k$-node Gauss–Legendre rule for $dx/2$ on $[-1,1]$, with nodes $x_j$ and weights $w_j$ of sum one. For the difference of logarithms use the single quantity
$$
 a\sum_{\substack{1\le j\le k\\\mathrm{quadrature\ nodes}}} w_j
 \operatorname{Re}\operatorname{Tr}\big[D_{a x_j}(U_{\rm hot})^{-1}
                         -D_{a x_j}(U_{\rm cold})^{-1}\big].
$$
At $k=14$, a value at least $-24688/10^5$ implies that a common bare hot-to-cold prior yields negative numerator at $-a$ and positive numerator at $+a$. A value at most $-24754/10^5$ implies the reverse orientation. These sufficient thresholds apply to the [translation-averaged Ward rows](running_mixture.md) on the original tubes and to common gauge- and translation-invariant reweightings retaining their stated enclosures. An observation selecting particular origins can change the row enclosures. The archived period-45 Ward solves give four source columns per mass. This trace requires all diagonal entries or an independently certified trace enclosure. Its value on the two period-45 anchors is open.

For the quadrature error let $P_k$ be the ordinary Legendre polynomial with $P_k(1)=1$. Symmetry permits the kernel $(z-x)^{-1}$. Polynomial exactness through degree $2k-1$, applied to $[P_k(z)^2-P_k(x)^2]/(z-x)$, gives the exact error
$$
 \int_{-1}^1\frac{dx/2}{z-x}-
 \sum_{\substack{1\le j\le k\\\mathrm{quadrature\ nodes}}}\frac{w_j}{z-x_j}
 =\frac{1}{P_k(z)^2}\int_{-1}^1\frac{P_k(x)^2}{z-x}\,\frac{dx}{2}.
$$
Every eigenvalue $z$ of $D_0/a$ has $\operatorname{Re}z\ge g/a>1$. All roots of $P_k$ are real in $(-1,1)$, so $|P_k(z)|\ge P_k(g/a)$. The integral of $P_k^2$ is $1/(2k+1)$ for $dx/2$. Triangularization gives the trace remainder at one start bounded by
$$
 \frac{n}{(g/a-1)(2k+1)P_k(g/a)^2}.
$$
This argument includes nondiagonalizable matrices. Adding the two tube errors gives the following strict bounds.

| Nodes per start | Error in the logarithmic change of odds |
|---:|---:|
| 12 | $48/10^6$ |
| 14 | $404/10^9$ |
| 16 | $35/10^{10}$ |

The [rational replay](replay_vacuum_odds.py) uses the archived floors, an upper dyadic endpoint for $a$, the three-term Legendre recurrence and rational logarithm enclosures for the two prior thresholds.

## Paired vacuum measurements on the existing period-36 and period-39 fields

For the four **eight-sweep** fields in the [sea archive](full_sea.md), take $a=1/2592$. For each probe use the same unit phases at $+a$ and $-a$, restore the subtracted linear control from the recorded first Lanczos coefficient, then subtract the cold log change from the hot. The mean quadrature differences of the saved binary64 projections, rounded outward to integers, are $(15,19)$ at period 36 and $(21,27)$ at period 39. The seeds, floating-point recurrences and quadrature control are as documented in the archive.

Here is a separate finite variance bound for exact projections with independent uniform fourth-root phases. Let $H_m=D_m^*D_m$ and use the Hilbert–Schmidt norm $\|\cdot\|_2$. In its eigenbasis the derivative of $\log H_m$ multiplies entry $ij$ of $H'_m$ by the divided difference of $\log$ at the positive eigenvalues $x_i,x_j$, with derivative $1/x_i$ on the diagonal. The integral representation of the logarithm gives this formula directly. The scalar inequality
$$
 \sqrt{xy}\left|\frac{\log x-\log y}{x-y}\right|\le1
$$
follows from $|v|\le|\sinh v|$ at $v=\frac12\log(x/y)$. Since $H'_m=D_m^*+D_m$ and $D_m H_m^{-1/2}$ is unitary, one obtains
$$
 \|(\log H_m)'\|_2\le
 \|H_m^{-1/2}H'_m H_m^{-1/2}\|_2\le2\|D_m^{-1}\|_2 .
$$
For a Hermitian matrix and independent fourth-root phases, the variance of the unnormalized quadratic form is the sum of the squared off-diagonal entries. Thus the variance for one phase vector applied to the *difference* of log Pfaffians is bounded by the square of $\frac12\int_{-a}^a\|D_m^{-1}\|_2\,dm$. This is where reuse of the same vector at both masses enters.

Let $W=\operatorname{Re}D_0$ be the Wilson kinetic operator. By the singular-value min–max principle on the upper spectral subspaces of $W$, the increasing singular values of $D_m$ are at least the corresponding eigenvalues of $W+mI$. For $c=1/1024\ge a$ and $\lambda\ge g$,
$$
 \frac1{\lambda+m}\le\frac{g+c}{g+m}\,\frac1{\lambda+c}.
$$
Expand $e^{-sW}$ in its nearest-neighbor walks. The modulus of each color and seam transport is at most one in operator norm. The normalized heat trace is bounded by that of the periodic scalar lattice kinetic operator on the same torus. Integration against $s e^{-cs}\,ds$ therefore bounds $n^{-1}\operatorname{Tr}(W+cI)^{-2}$ by
$$
 \frac1{N^4}
 \sum_{\substack{k\in\{0,\ldots,N-1\}^4\\\mathrm{periodic\ momenta}}}
 \left[c+\sum_{\substack{i=1,\ldots,4\\\mathrm{lattice\ axes}}}
       (1-\cos(2\pi k_i/N))\right]^{-2}.
$$
Multiplying this last expression by $n(g+c)^2\operatorname{atanh}(a/g)^2$ bounds the single-vector variance. The replay evaluates an upper bound by integer convolution of four lower-rounded dispersion tables. It uses $\sin u\ge u(1-u^2/6)$ and $\sin u\ge2u/\pi$ on $[0,\pi/2]$. With 64 independent phases per field and independent starts, the variances of the two differences of means are below $7/40$ and $97/500$. Chebyshev and the union bound give simultaneous absolute sampling radii 6 and 7 with probability above $99/100$ in the ideal experiment. The deterministic quadrature and floating-point errors of the stored projections are distinct from that probability statement. No period-45 trace or unrestricted Ward sign follows from these earlier fields.
