# The October OPE in the reflected Hilbert norm

Fix the submitted pure Wilson hierarchy, its final table, and its common OPE reader. Write $\langle\cdot\rangle_s$ for a character phase or the mixed table. Its positive-time words have the Osterwalder–Schrader inner product $\langle V,W\rangle_s=\langle\theta V\,W\rangle_s$. Here $\theta$ reflects time, reverses the word, and reflects and conjugates its labels. The empty word is the unit vector $\Omega_s$. The same final witness supplies the mixed-exterior estimates. [Common source witness](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Independent/Core.lean#L18-L24) · [Reflected positive words](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/OS/Schwinger.lean#L68-L87) · [Every viewing table](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/OPE/Eye/Views.lean#L25-L35)

The registered representatives of the filtered fields can be used in each word because every viewing table respects the same field quotient. The reflection of a registered token applies its conjugation and coordinate reflection at the same degree. The reflected singleton thus supplies a fixed exterior label, and the Gram pairing is conjugate-linear in its first word. [Reflected tokens](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/OS/Schwinger.lean#L52-L66)

Let $W_r$ be a word of fixed field labels and total filtration weight $w$. Its center $o$ has fixed positive time. Its insertion points obey $|x_i-o|\le Mr$ and $|x_i-x_j|\ge\eta r$ for $i\ne j$, where $M\ge0$ and $\eta>0$ are fixed. Write $P_D(r)$ for the reader's finite sum of fields through degree $D$ inserted at $o$, with its actual OPE coefficients. For every integer $D\ge0$ and $\epsilon>0$, all sufficiently small $r>0$ satisfy

$$
\|W_r-P_D(r)\|_s\le r^{D+1-w-\epsilon}.
\tag{1}
$$

**Two collapsing clusters.** The submitted mixed-exterior theorem bounds the exponential rate of the tested remainder through degree $m$ by

$$
w a-(m+1)(a-b)+w'c.
$$

The clock is $-\log r$. Here $a$ controls the cluster radius, $b$ bounds the approach of the exterior insertions to its center, and $c$ bounds their approach to one another. The exterior has total weight $w'$. The conditions are $0<a$, $0\le b<a$ and $b\le c$. The reflected copy of the word has internal separations at least $\eta r$, and its distance from $o$ is at least the positive time coordinate of $o$ for small $r$. Thus $a=c=1$ and $b=0$ are admissible. For the residual $E_m=W_r-P_m(r)$ and every $\delta>0$,

$$
|\langle W_r,E_m\rangle_s|\le r^{m+1-2w-\delta}.
\tag{2}
$$

For every $q>1$, $r^q<\eta r$ eventually. For every $q>0$, $r^q$ eventually falls below the fixed distance from $o$ to the reflected exterior. These verify the logarithmic separation hypotheses. The public fixed-clearance estimate additionally requires a positive lower bound for the reflected cluster's internal separations. [Mixed-exterior remainder](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/OPE/Orbits/Gain.lean) · [Two-cluster Lean specialization](TwoClusterOPE.lean) · [Public quantifiers](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/checks/OPESpec.lean)

**Hilbert norm.** Write $c_{j,\kappa}(r)$ for the reader coefficient of channel $\kappa$ in degree $j$ and $V_{j,\kappa}$ for its single-insertion vector at $o$. The reflected singleton stays at fixed distance, so the fixed-clearance remainder and coefficient estimates give, simultaneously through degree $m$,

$$
|\langle V_{j,\kappa},E_m\rangle_s|\le r^{m+1-w-\delta},
\qquad |c_{j,\kappa}(r)|\le r^{j-w-\delta}.
$$

With $N_m$ the number of channels through degree $m$, the Gram identity and $r<1$ give

$$
\begin{aligned}
\|E_m\|_s^2
&=\langle W_r,E_m\rangle_s-
\sum_{\substack{0\le j\le m,\;\kappa\in Q.\mathrm{channels}(j)\\
                 \mathrm{OPE\ channels}}}
 \overline{c_{j,\kappa}(r)}\,\langle V_{j,\kappa},E_m\rangle_s,\\
\|E_m\|_s^2&\le(1+N_m)r^{m+1-2w-2\delta},
\end{aligned}
$$

where $Q$ denotes the submitted reader. Each $\|V_{j,\kappa}\|_s$ is finite by its reflected two-point function at fixed separation. The finitely many norms are bounded over phases by continuity on the compact character space and in their probability average by the same bound. Choose $m=2D+1$. The reader fixes all coefficients before the truncation order, so

$$
\begin{aligned}
\|W_r-P_D(r)\|_s
&\le\|E_m\|_s+
\sum_{\substack{D<j\le m,\;\kappa\in Q.\mathrm{channels}(j)\\
                 \mathrm{OPE\ channels}}}
|c_{j,\kappa}(r)|\,\|V_{j,\kappa}\|_s\\
&\le\left(\sqrt{1+N_m}+
\sum_{\substack{D<j\le m,\;\kappa\in Q.\mathrm{channels}(j)\\
                 \mathrm{OPE\ channels}}}
\|V_{j,\kappa}\|_s\right)r^{D+1-w-\delta}.
\end{aligned}
$$

The companion Lean file specializes the mixed-exterior estimate on the actual final witness and proves the Hilbert inequality for a finite family of coefficients and reflected Gram bounds. The identification of its inputs with the registered words, the stress normalization, and the measured subtraction below are the written arguments here.

Take $\delta=\epsilon/2$ and decrease the radius to absorb the prefactor. The bound holds uniformly for the allowed shapes and viewers. A sequence of violating configurations and viewers with radii decreasing to zero would satisfy the same source rate bounds along that sequence. [Coefficient independence and common truncation](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/OPE/Orbits/System.lean#L24-L59)

**Stress trace.** For the common centered trace $\Theta$ of the $SU(2)$ witness, take $W_r=\Theta(o+rn/2)\Theta(o-rn/2)$ with $|n|=1$. Then $w=8$, and the filtered space through $D=3$ consists of multiples of the unit. The resulting $P_3=z(r,n)\Omega_s$ has a scalar coefficient common to all phases. Its difference from the selected vacuum two-point function is at most $r^{-4-\delta}$ by the empty-exterior remainder. The submitted selected trace limit gives

$$
\lim_{r\downarrow0}
\left\|r^8\log^2(1/r)W_r-\frac9{\pi^4}\Omega_s\right\|_s=0.
\tag{3}
$$

Let $\Pi_s$ be the orthogonal projection onto $\mathbb C\Omega_s$. From (1),
$\|(1-\Pi_s)W_r\|_s\le r^{-4-\epsilon}$. For two such positive-time pairs $W_r,V_t$ with fixed centers, Cauchy–Schwarz gives, for independently small $r,t>0$,

$$
\left|\langle\theta V_t\,W_r\rangle_s
-\langle\theta V_t\rangle_s\langle W_r\rangle_s\right|
\le t^{-4-\epsilon}r^{-4-\epsilon}.
\tag{4}
$$

Both expectations in the subtraction are taken in the same state. [Scalar filtered packet](trace_with_spectators.md) · [Selected trace normalization](su2_dimension_and_trace.md)

**Degree-four subtraction in norm.** At the same positive-time center, take the 22 separated mixed-table calibration words $B_i$ and the fields $v_j$ from the degree-four reconstruction. In their invertible matrix $M$, the entry in row $i$ and column $j$ is $\langle v_j(o)B_i\rangle_{\rm mixed}$. Let $U_i$ be the linear combination given by column $i$ of $M^{-1}$ in the basis $v_j$. Thus $\langle U_i(o)B_k\rangle_{\rm mixed}=1$ for $i=k$ and $0$ for $i\ne k$. For $W_x=\Theta(o+x/2)\Theta(o-x/2)$ write $K_i(x)=\langle W_x B_i\rangle_{\rm mixed}$. The ordinary $D=4$ remainder bounds the difference between each $K_i(x)$ and the corresponding coordinate of the field packet $P_4(x)$ by $|x|^{-3-\epsilon}$. Equation (1) with $D=4$ gives the same bound for the norm of $W_x-P_4(x)$. Consequently, for small $|x|>0$ and every $0<\epsilon<1$,

$$
\left\|W_x-
\sum_{\substack{1\le i\le22\\\mathrm{calibration\ words}}}
K_i(x)U_i(o)\right\|_s
\le
\left(1+\sum_{\substack{1\le i\le22\\\mathrm{calibration\ words}}}
\|U_i(o)\|_s\right)|x|^{-3-\epsilon}.
\tag{5}
$$

At nonzero $x$ each $W_x$ is norm-continuous in $x$, since the four terms of $\|W_x-W_y\|_s^2$ are separated continuous correlations near $y=x$. Thus the residual in (5) is strongly measurable. Its integral in Hilbert norm over $0<|x|<R$ is bounded by the prefactor in (5) times $2\pi^2R^{1-\epsilon}/(1-\epsilon)$. The subtracted product therefore has a locally integrable Hilbert-vector representative in relative position. [Calibration and separated Wilson measurements](trace_calibration_words.md)

For the mixed table the Wilson realization first takes the fine-mesh limit at each volume for disjoint smooth tests, then the extracted volume limit, then the point limits at fixed positive pair radii, and finally the pair radii to zero. Phase evaluations retain the submitted character prescription. [Ordered lattice realization](trace_with_spectators.md)
