# The stress-trace pair on fixed positive-time words

Independent written scope review by OpenAI Codex for Li Botao, 25 November 2026. Fix the funded $SU(2)$ unselected table, its common reader and a fixed positive-time word $B$ of total filtration degree $u$. Its insertion points are distinct and avoid the positive-time center $o$. Let $W_r$ be the degree-eight trace pair at $o\pm rn/2$, $|n|=1$, and $P_m$ its reader packet through degree $m$. Brackets below denote the OS vector represented by a word.

**Mixed exterior.** The finite set consisting of $o,\theta o$, the points of $B$, and their time reflections has positive minimum separation: points on opposite halves have opposite time signs. For small $r$ the raw exterior $(B,\theta B,\theta W_r)$ has fixed clearance from $o$. All its internal distances have a fixed positive lower bound except the distance $r$ within $\theta W_r$. Thus $a=c=1$, $b=0$ obey the source hypotheses: for every $q>1$, $r^q<r$ eventually, and for $q>0$, $r^q$ eventually lies below any fixed positive clearance. For the exterior $(B,\theta B,\theta U_{j,i}(o))$, all distances and the clearance are fixed, so $b=c=0$. Here $U_{j,i}$ is the reader's field in channel $i$ of degree $j$. Each reflected label has its original degree. The source's `all_rate` applies directly to this exterior, whose points may occupy several separated regions. [Separation definitions](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/OPE/Shape.lean#L17-L21) · [Mixed-exterior rate](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/OPE/Orbits/Separated.lean#L19-L28)

Write $w=8$ and $E_m=W_r-P_m$. For every $\delta>0$ and sufficiently small $r>0$, the two rates give

$$
|\langle[W_rB],[E_m B]\rangle|\le r^{m+1-2w-2u-\delta},\qquad
|\langle[U_{j,i}(o)B],[E_m B]\rangle|\le r^{m+1-w-\delta}.
$$

The coefficient $c_{j,i}$ is fixed by the pair and center before an exterior or truncation is chosen, with $|c_{j,i}|\le r^{j-w-\delta}$. The same representatives work in all Gram terms, since the table respects the field quotient at separated insertions. The norm $\|[U_{j,i}(o)B]\|$ is finite by its separated reflected correlation. Writing $N_m$ for the number of channels through $m$, conjugate linearity in the first slot gives

$$
\|[E_m B]\|^2\le r^{m+1-2w-2u-\delta}+N_m r^{m+1-2w-2\delta}
\le (1+N_m)r^{m+1-2w-2u-2\delta}.
$$

For $m=2D+1+2u$ the square root has exponent $D+1-w-\delta$. The finitely many omitted terms of degrees $D<j\le m$ each have this same upper bound times $\|[U_{j,i}(o)B]\|$. Taking $\delta=\epsilon/2$ and decreasing $r$ absorbs the finite prefactor. Thus $\|[(W_r-P_D)B]\|\le r^{D+1-w-\epsilon}$. The threshold depends on $B$. [Common coefficients and exact tested packet](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/OPE/Orbits/System.lean#L16-L25) · [Coefficient bound](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/OPE/Orbits/Kernel.lean#L60-L65)

For $D=3$, $P_3=c_r\mathbf1$ and $[P_3 B]=c_r[B]$ by insertion of the unit. The empty-exterior bound gives $|\langle W_r\rangle-c_r|\le r^{-4-\epsilon}$. The known unselected mean and $0<\epsilon<4$ therefore give

$$
\lim_{r\downarrow0}\left\|r^8\log^2(1/r)[W_rB]-\frac9{\pi^4}[B]\right\|=0.
$$

Finite linear combinations follow by the triangle inequality. The word vectors span densely. To approximate a word containing $o$, use spatial translations tending to zero and avoiding the finite list of displacements that put any point at $o$. Spatial translation is norm continuous on these vectors. For each presented combination, adjoining the two points is defined for a sufficiently small radius depending on its support. If two combinations represent the same OS vector, their weighted inserted difference tends to zero. Hence the limiting assignment is $(9/\pi^4)I$ on the dense span and extends to the Hilbert space. An operator at each fixed $r$ would additionally require a common domain and preservation of null relations by adjoining the pair. [Trace normalization](reflected_two_cluster_ope.md) · [Scalar packet and unit insertion](ScalarOPEWithSpectators.lean#L16-L41) · [Dense span](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Hilbert/Kolmogorov.lean#L34-L38) · [Continuity of spatial translates](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/OS/Dynamics.lean#L46-L55)

**Finite Wilson realization.** At fixed $r$, choose an extracted period placing every required point strictly inside the fundamental box. Then choose a mesh above every chosen token’s reference mesh level with the positive-time footprints strictly between both seams. Use the literal reflections of the rounded sites and the source reflected tokens. The squared norm of $r^8\log^2(1/r)W B-(9/\pi^4)B$ expands into the four Gram terms of the two raw words $WB,B$. Apply the full-mesh and extracted-period limits on common tails to this finite list. All bra–ket combinations are separated, including for a finite linear combination of spectator words, because the two halves have opposite time. At each cutoff the residual is itself interior. Cauchy–Schwarz and the normalized residual (zero when null) identify its norm with the supremum against the full finite interior unit ball. The displayed zero limit consequently holds for this supremum in the order mesh, extracted period, radius. Its bra may vary with all three parameters. [Finite Gram and sharp bound](OctoberWilsonReflectedSiteGram.lean#L11-L44) · [Full mesh and period convergence](OctoberWilsonRawSites.lean#L15-L56)
