# A positive registered Wilson trace at three fixed separations

Fix the constructed pure $SU(2)$ family, its mixed table $S$, its accepted final witness $F$, and its full fine-mesh limit along the prescribed period sequence. For the bound uniform in all characters use the phase-comparison estimate supplied by the OPE services on this same table. [Common construction](OctoberConstruction.lean) Use the same degree-four field $\Theta=\mathrm{TraceExtension.center}(F)$ in all phases. Let $v=S.\mathrm{representative}(4,\Theta)$ be its raw label. The committee proof obtains a separated test from the fact that the mixed kernel is nonzero. Here the locations and shapes of all tests are fixed before choosing $F$. [Committee two-point argument](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/checks/TwoPointPhysicalObservable.lean#L78-L147) · [Center identification](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/checks/AFSourceBridge.lean#L14-L37)

## A common positive test

Write $K_\chi(s)$ for the trace pair at Euclidean separation $s>0$ in character $\chi$. Translation and orthogonal covariance, and invariance of the trace, make this a function of the distance. Its time-axis value is the norm squared of the one-field positive-time word with insertion at time $s/2$. Pairing words at times $s/2$ and $u/2$ gives

$$
 K_\chi(s)\ge0,\qquad
 K_\chi((s+u)/2)^2\le K_\chi(s)K_\chi(u).
$$

The same identities hold for the mixed table. They follow from the positive Gram form of the original words. Its phase positivity follows because the operator for a finite quadratic combination of reflected words is $Y^*Y$, and its character is nonnegative. [Phase Gram construction](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Work/B08.lean#L27-L64) · [Trace word](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Trace/Estate.lean#L45-L77) · [Phase covariance](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Phase/Mixture.lean#L136-L146)

The selected trace has ultraviolet coefficient $9/\pi^4$. The source's logarithmic phase-comparison estimate transfers this coefficient to the phase-centered trace of every character. Using the selected mean $m_*$ instead of the phase mean $m_\chi$ adds $(m_\chi-m_*)^2$ to the phase-centered pair. Thus $s^8\log^2(1/s)K_\chi(s)\to9/\pi^4$. In particular every $K_\chi$ is positive near zero. If $K_\chi(R)=0$, the Gram inequality gives $K_\chi(t)=0$ for every $t>R/2$. Reapplying the inequality gives zero for $t>R/2^j$ for every positive integer $j$, a contradiction. Consequently $K_\chi(t)>0$ at every $t>0$. [Phase comparison](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Trace2/Transfer.lean#L222-L261) · [Change of mean](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Trace2/Transfer.lean#L178-L203) · [Selected short-distance coefficient](SU2TraceWitness.lean)

For the mixed conclusion alone one can use the original compactness argument with just the selected ultraviolet law. Its coefficient and the same zero-propagation argument give $K_{\chi_*}(s)>0$ at every $s>0$, where $\chi_*$ is the selected character. The neighborhood $U_s=\{\chi:K_\chi(s)>K_{\chi_*}(s)/2\}$ is nonempty and open, and the character probability $\mu$ has full support. Positivity and the barycenter formula give $K_S(s)\ge K_{\chi_*}(s)\mu(U_s)/2>0$. This suffices for the fixed finite measurements below even without a quantitative phase-comparison rate. [Original selected-to-mixed proof](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/checks/TwoPointPhysicalObservable.lean#L57-L94)

At each fixed $s$, $K_\chi(s)$ is continuous on the compact character space. Define two finite constants for this family,
$m=\min_\chi K_\chi(1/4)>0$ and $M=\max_\chi K_\chi(1/8)>0$. The logarithm of each $K_\chi$ is continuous and midpoint convex, hence convex. For any $R\in[31/32,33/32]$, its secant slopes give

$$
 K_\chi(R)\ge K_\chi(1/4)
 \left(\frac{K_\chi(1/4)}{K_\chi(1/8)}\right)^{8(R-1/4)}
 \ge m\min(1,m/M)^{25/4}>0 .
$$

The exponent $25/4$ equals $8(33/32-1/4)$. Averaging gives the same bound for $K_S(R)$, the mixed kernel. [Character compactness](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Ground/Spectrum.lean#L126-L140) · [Continuity and barycenter for this field](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/checks/TwoPointPhysicalObservable.lean#L43-L76)

Let $b$ be the nonnegative bump on $\mathbb R^4$ obtained by dividing the following function by its positive integral:

$$
 x\longmapsto
 \begin{cases}
 \exp[-1/(1-64^2\|x\|^2)],&\|x\|<1/64,\\
 0,&\|x\|\ge1/64 .
 \end{cases}
$$

For $t>1/32$ let $b_t(x)=b(x-(t/2)e_{\rm time})$ and let $\theta$ reflect the time coordinate. The fixed joint test $f_t(x,y)=b_t(\theta x)b_t(y)$ is separated and has integral one. Define the real smeared value $A_\chi(t)=\int f_t(x,y)K_\chi(\|x-y\|)\,dx\,dy$, and similarly $A_S$. Every such value is strictly positive. For $t=1$ the pair distances lie in $[31/32,33/32]$, so the explicit phase-uniform bound above applies to $A_\chi(1)$ and $A_S(1)$.

## A finite lower bound from two measurements on the same torus

The reflected mixed pairing of $b_s$ and $b_u$ equals $A_S((s+u)/2)$ by translation invariance. Indeed translating both coordinates by $(s-u)e_{\rm time}/4$ moves their centers from $(-s/2,u/2)$ to $(-(s+u)/4,(s+u)/4)$. Cauchy–Schwarz gives $A_S((s+u)/2)^2\le A_S(s)A_S(u)$. Apply this for $s=(j-1)/8$, $u=(j+1)/8$, $2\le j\le7$. The seven adjacent ratios are nondecreasing. Therefore

$$
 A_S(1)\ge A_S(1/4)
 \left(\frac{A_S(1/4)}{A_S(1/8)}\right)^6
 =\frac{A_S(1/4)^7}{A_S(1/8)^6}>0.
$$

The same inequality holds separately in each character. [Smeared Gram and Hilbert pairing](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Work/B08.lean#L182-L203)

At cutoff $N$ and period $p$ take the real Wilson smear $W_{N,p}(t)=\operatorname{Re}\,\mathrm{smears}(C,N,p;(v,v),f_t)$. The finite formula sums the product of the two calibrated lattice insertions against the translated joint bump, integrates it against the normalized Wilson law, and multiplies by $a_N^8$. The mixed full-mesh theorem gives the three iterated limits $A_S(1/8),A_S(1/4),A_S(1)$. All three are positive. On their common suitable periods the rational function of these three real smears therefore has iterated limit

$$
 \lim_{k\to\infty}\lim_{N\to\infty}
 \frac{W_{N,p_k}(1)\,W_{N,p_k}(1/8)^6}{W_{N,p_k}(1/4)^7}
 =\frac{A_S(1)A_S(1/8)^6}{A_S(1/4)^7}\ge1,
 \qquad p_k=o.\mathrm{per}(k).
$$

For every $0<\eta<1$ there is $k_0$ and for each $k\ge k_0$ a mesh threshold $N_0(k)$ such that all $N\ge N_0(k)$ satisfy

$$
 W_{N,p_k}(1)>
 (1-\eta)\frac{W_{N,p_k}(1/4)^7}{W_{N,p_k}(1/8)^6}>0 .
$$

In particular $\eta=1/2$ gives a finite lower bound in terms of two shorter-distance measurements on that same Wilson ensemble. An absolute family-dependent lower bound on the same ordered tail is $\tfrac12m\min(1,m/M)^{25/4}$. The supplied ordered convergence quantifies the two thresholds by eventuality. The numerical starting cutoff and a bound on $N_0(k)$ uniform in $k$ require additional rates. [Finite Wilson product](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Extraction/LatticeFamily.lean#L68-L72) · [Full-mesh smears](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Extraction/Limits.lean#L24-L35) · [Order of thresholds](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Extraction/Orders.lean#L59-L79)

The [Lean proof](MatchedTracePositivity.lean) derives the half-space condition from the radius and centers, moves translated half-bumps through the Gram form using time-translation invariance, and proves the six-minor and strict finite-cutoff inequalities. Its inputs are the common one-step bump translation, the eight positive continuum diagonal readings proved above, and full-mesh ordered reads. The formal lattice pairing uses the literal reflected raw label in its first slot. Its quotient is the same self-adjoint trace, so the written argument also applies with the same raw lift in both slots.
