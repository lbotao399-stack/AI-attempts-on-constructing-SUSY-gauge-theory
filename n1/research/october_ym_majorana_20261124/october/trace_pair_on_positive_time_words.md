# The centered trace pair on positive-time Wilson words

Fix the unselected October $SU(2)$ table and a center $o$ of positive time. Write $W_r$ for its designated centered stress traces at $o+rn/2$ and $o-rn/2$, with $n$ a fixed unit Euclidean direction. Let $B$ be a fixed word at distinct positive-time points outside $o$. The brackets $[B]$ denote its vector in the reflected Schwinger space, with $\|[B]\|^2=\langle(\theta B)B\rangle$ and $\theta$ the conjugate time reflection. Then

$$
\lim_{r\downarrow0}
\left\| r^8\log^2(r^{-1})[W_r B]-\frac{9}{\pi^4}[B]\right\|=0 .
\tag{1}
$$

The trace pair has total weight $w=8$. Let $P_m(r)$ be its common OPE packet through degree $m$ at $o$, and let $E_m=[W_r B]-[P_m(r) B]$. The integer $\mathrm{weight}(B)$ is the sum of the filtration degrees in $B$. For a target grade $D$, take

$$
m=2D+1+2\,\mathrm{weight}(B).
$$

In $\langle[W_r B],E_m\rangle$ the exterior consists of $B,\theta B,\theta W_r$. Its distances to $o$ are bounded below by a positive constant. The two points in $\theta W_r$ have separation $r$, and every other exterior separation is bounded below independently of $r$. Thus the source rate parameters for the cluster radius, the exterior's distance from the center, and its internal separations are respectively $1,0,1$. For any $\delta>0$ the mixed-exterior estimate gives, at sufficiently small $r$,

$$
|\langle[W_rB],E_m\rangle|
\le r^{m+1-2w-2\mathrm{weight}(B)-\delta}
=r^{2(D+1-w)-\delta}.
$$

For a fixed output field $V$ at $o$ the exterior in $\langle[V(o)B],E_m\rangle$ is $B,\theta B,\theta V(o)$. All its separations and its distances to $o$ have fixed positive lower bounds. The fixed-clearance estimate gives $|\langle[V(o)B],E_m\rangle|\le r^{m+1-w-\delta}$. Both tests use exactly the same coefficients of $P_m(r)$. [Mixed-exterior bound](OctoberTraceWordGram.lean) · [Kernel check](positive_time_word_replay.json) · [Common OPE coefficients and rates](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/OPE/Orbits/Separated.lean#L25-L31)

The coefficient of a degree-$j$ output field is bounded by $r^{j-w-\delta}$ for sufficiently small $r$. Expand the first slot of $\langle E_m,E_m\rangle$ and apply the preceding two bounds. Each product of a coefficient and a single-field error is bounded by $r^{m+1+j-2w-2\delta}$. Since $j\ge0$ and $m+1\ge2(D+1)$, taking the square root gives a bound by a fixed multiple of $r^{D+1-w-\delta}$ for $0<r<1$. Removing output grades $D<j\le m$ costs at most another fixed multiple of that power because each $[V(o)B]$ has finite norm. There are finitely many channels. Taking $\delta<\epsilon$ absorbs these constants and gives

$$
\|[W_r B]-[P_D(r)B]\|\le r^{D+1-w-\epsilon}.
$$

At $D=3$ the packet is scalar. Its value differs from the selected vacuum trace pair by at most $r^{-4-\epsilon}$, by testing with the empty word. Multiplication by $r^8\log^2(r^{-1})$ kills both remainders when $0<\epsilon<4$. The selected trace pair has weighted limit $9/\pi^4$, which proves (1). Finite linear combinations satisfy (1) by linearity. The represented words avoiding $o$ span a dense subspace: translate any fixed word by arbitrarily small spatial displacements avoiding the finitely many forbidden placements and use strong continuity of spatial translations. For two preparations defining the same vector, their weighted limits agree. [Finite-channel Gram estimate](TwoClusterOPE.lean) · [Scalar packet](ScalarOPEWithSpectators.lean) · [Space translations](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/OS/Dynamics.lean#L46-L55)

At finite cutoff, use the registered lifts of $B$ and the two traces at their rounded sites. Reflect the resulting sites and tokens to evaluate each Gram entry. At fixed small $r$ and sufficiently large period, these are separated configurations and their stencils fit inside the two strict time halves. The squared finite reflection norm of
$r^8\log^2(r^{-1})W_rB-(9/\pi^4)B$ expands into four such moments. Each has a full mesh limit at fixed period and then the unselected limit along the same extracted periods. The finite Gram inequality gives (1) against every cutoff-dependent positive-half bra of reflection seminorm at most one, uniformly in that bra. In particular, if $\langle(\theta B)B\rangle_S>0$, on the actual Wilson ensemble

$$
\lim_{r\downarrow0}\lim_{k\to\infty}\lim_{N\to\infty}
r^8\log^2(r^{-1})\,
\frac{\langle(\theta B) W_r B\rangle_{N,p(k)}}
     {\langle(\theta B)B\rangle_{N,p(k)}}=\frac9{\pi^4}.
$$

The finite denominator is positive on the ordered cutoff tails by convergence to its strictly positive limit. The ket $B$ and its positions are fixed. The mesh threshold may depend on the chosen period and separation. [Raw-site convergence](OctoberWilsonRawSites.lean) · [Finite Gram identity](OctoberWilsonReflectedSiteGram.lean)

[Independent AI scope review](trace_pair_on_fixed_words_scope_review.md)
