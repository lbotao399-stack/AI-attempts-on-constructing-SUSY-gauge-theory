# A positive thermal law at the precision of the physical Ward Wronskian

Li Botao, human operator. OpenAI Codex, derivation. Wilson–Majorana B08, [Issue 15][issue], branch input `138356d1f933a3733b74b82ce03284d3d57a2956`. Use the original antiperiodic temporal seam, periodic spatial links and spin, period $3\mid N$, and $\beta=4\log N$. Write $W_s$ for the spin-independent spatial covariant Wilson half-Laplacian at one time. Each spatial bond contributes half its squared covariant difference. Write $d=N^{-2/3}$ and intersect $-d\le m\le1/2592$ with the original bare mass cap.

There is a single mass-independent spatial multiplier $0\le G\le1$ whose product over the $N$ times gives a positive gauge probability after integrating the original gluino. Every retained field satisfies $\operatorname{Re}D_m\ge dI$ for the original, unmodified Wilson matrix. The restricted thermal transfer is positive. For each fixed finite collection of the project's polynomial local source words, including the full centered Ward currents and either ordered supersymmetry variation of the cutoff, the cutoff errors in physical signed-vacuum units are bounded by $e^{-cN\log N}$ for some $c>0$ and all sufficiently large admitted periods. Spatial translation sums, original clocks and polynomial cutoff normalizations are included. We derive the absolute error before using the physical current lower bound.

## A low eigenvalue on a specified spatial slice

For a nonzero undivided marked polynomial $F$, use probability proportional to $|F|$ times the original one- or two-history Wilson weight. Suppose its degree in each individual fundamental link quaternion is at most a fixed integer $D$. The constants below may depend on $D$. For $0<u$ sufficiently small and $C_D(1+\beta)u\le1/2$,
$$
 \Pr_{|F|}\{\lambda_{\min}(W_s)\le u\}
 \le C_D N^3 u^{-1}
 \exp\!\left[-c\min(N^3,u^{-3/2})
                \log\frac{1}{C_D(1+\beta)u}\right].                 \tag{1}
$$
The [four-dimensional marked kinetic estimate][kinetic] supplies the conditional density of an individual adjoint transport applied to a fixed unit color direction, at most $C_D(1+\beta)$ relative to uniform sphere probability. Its bound allows arbitrary fixed values of the other links, including all temporal links, and an entire second history. Null conditional fibers have zero undivided weight.

Here is the spatial counting argument. A real normalized eigenvector of energy at most $u$ has site amplitudes $a_x$ and, where $a_x>0$, unit directions $n_x$. For an edge $(x,y)$ with transport $R$, its squared difference is $(a_x-a_y)^2+a_xa_y|n_x-Rn_y|^2$. Integrating components of $\{a_x^2>h\}$ in $h$, weighted by component size $k$, gives total weight one. Their integrated edge boundary is at most $\sqrt{2u}\sqrt{12}$ by Cauchy–Schwarz, and their integrated sum of internal squared direction errors is at most $2u$. Markov's inequality gives one component with boundary at most $16\sqrt u\,k$ and direction error at most $8uk$. The sum of the two failure bounds is at most $\sqrt{24}/16+1/4<1$.

Dropping a coordinate gives three projections of that set. Their cardinalities have product at least $k^2$ by the discrete Loomis–Whitney inequality. In each orientation at most $k/N$ lines are full and each other occupied line contributes at least two boundary edges. Hence the boundary is at least $6(k^{2/3}-k/N)$, so $k\ge(8\sqrt u/3+1/N)^{-3}$. Of its $3k-|\partial S|/2$ internal edges at least $k$ remain after removing a fixed spanning tree when $8\sqrt u\le1$.

Condition on the tree transports, and round the directions to a $\sqrt u$-net on the unit color sphere. The total internal squared mismatch after rounding is at most $16uk+8u(3k)=40uk$. There are at most $C/u$ choices at the tree root. For each parent and tree transport, the sum over the child net of the exponential of minus its squared chord mismatch divided by $u$ is bounded by an absolute constant, by counting disjoint caps in concentric annuli. Summing from leaves to root and multiplying by $e^{40k}$ bounds the number of admissible rounded assignments by $C^k/u$. On each of the selected $k$ off-tree links the conditional exponential mean is at most $C_D(1+\beta)u/4$, since a Haar sphere squared chord is uniform on $[0,4]$. Iterating the conditional bound, paying a second $e^{40k}$ for the total mismatch, and counting at most $N^3 6^{2(k-1)}$ traversals of a doubled spanning tree gives (1) by a geometric sum. The bound holds uniformly in source coefficients and their cancellations.

At $u=3N^{-2/3}$, its right side, even after summing over $N$ times in both histories, is at most $e^{-cN\log N}$. The exponential order for a single slice can also be bounded from below. For $L=\lceil10/\sqrt u\rceil\le N-2$, force the internal bonds of a spatial cube of side $L$ into fundamental operator-norm balls of radius $\sqrt u/16$ about the identity. The normalized first scalar Dirichlet sine product, extended by zero and times one color direction, has energy at most
$$
 2\big[3(1-\cos(\pi/(L+1)))\big]+3(2\sqrt u/16)^2<u .
$$
Indeed the adjoint transport error is at most twice the fundamental chord and $|v+w|^2\le2|v|^2+2|w|^2$. Boundary edges have a zero endpoint and cost their original scalar energy.

For any nonzero one-link fiber polynomial of degree at most $D$, its Haar absolute integral on a chord ball of radius $0<r<1$ about identity is at least $c_D r^{2D+3}$ times its full Haar absolute integral. In stereographic coordinates $y$ from the opposite pole the polynomial equals $p(y)/(1+|y|^2)^D$, with $\deg p\le2D$. The full Haar integral is bounded by a constant times the largest coefficient of $p$, by compactness or the explicit Haar Jacobian. The ball contains $|y|\le r/2$, where denominator and Jacobian are bounded above and below. Scale that Euclidean ball to the unit ball. Its polynomial absolute integral controls the largest coefficient of the rescaled polynomial by finite-dimensional norm equivalence. This proves the indicated power. The Wilson density at the varied link has max/min at most $e^{12\beta}$. Thus successive conditioning on at most $3L^3$ internal links gives
$$
 \Pr_{|F|}\{\lambda_{\min}(W_s)\le u\}
 \ge \exp[-C_D u^{-3/2}(1+\beta+\log(1/u))].                        \tag{2}
$$
Together (1) and (2) put the probability at $u=3N^{-2/3}$ between $e^{-C_DN\log N}$ and $e^{-c_DN\log N}$. The lower estimate is for the absolute marked law, including a nonzero full Ward mark. It makes no assumption about the sign of that mark on the cube event.

## Spatial multiplication and global spinor variations

The spectrum of $W_s$ is contained in $[0,6]$. Put $k=\lceil(6/d)\log(6N^3)\rceil$. At each time evaluate
$$
 H=\frac{\operatorname{Tr}_{\rm color,sites}(I-W_s/6)^k}{(1-2d/6)^k},
 \qquad G=h(H).
$$
Use a fixed smooth $h$ taking values in $[0,1]$, equal to one on $(-\infty,1/2]$ and zero on $[1,\infty)$. If $\lambda_{\min}\le2d$ then $H\ge1$. If $\lambda_{\min}\ge3d$ then
$$
 H\le3N^3\left(1-\frac d{6-2d}\right)^k\le\tfrac12 .
$$
Each trace uses only spatial closed walks of length at most $k$. The scalar $G$ can depend on the entire slice. Let $\Phi$ be the product of these $G$ over all times. On $\Phi>0$ the temporal Wilson bond form is positive and each spatial form exceeds $2dI$. Therefore $\operatorname{Re}D_m\ge dI$ and $\|D_m^{-1}\|\le1/d$. Accretive interpolation to the identity and charge-normalized Pfaffian orientation give a strictly positive Pfaffian there. If $T_{\rm sp}$ is the original positive transfer in the spatial representation, the new partition is
$$
 Z_{m,\Phi}=\operatorname{Tr}\big[(G^{1/2}T_{\rm sp}G^{1/2})^N\big] .
$$
This follows by inserting the gauge-invariant spatial multiplication at each clock of the original thermal transfer and cycling its square roots. The transfer retains temporal reflection positivity with the original fermion ordering. The nonvanishing of the partition for all sufficiently large $N$ also follows from the estimate below.

For a fixed link generator, the norms of the first two derivatives of $W_s$ are bounded independently of $N$. In the differentiated trace every remaining power of $I-W_s/6$ is a contraction. At orders one and two there are at most $k$ and $k^2+k$ terms, respectively. Their ordinary trace bound costs $3N^3$ times operator norms. Also $(1-2d/6)^{-k}\le e^{2kd/3}$ for $d\le1$. All the resulting scalar coefficients and their second mixed derivatives have polynomial bounds in $N$. Each term differentiated from $G$ is supported where $\lambda_{\min}(W_s)\le3d$.

Let $Q_\xi$ be the original lattice change of variables with global commuting four-spinor ghost $\xi$, including the physical temporal seam. In $Q_\xi\Phi$ and both $Q_\eta Q_\xi\Phi$ and $Q_\xi Q_\eta\Phi$, expand the original local link/gluino variation in ordered monomials. After choosing their indices, the differentiated scalar coefficients just bounded multiply fixed-degree gluino and link words. The number of terms, physical ghost factors and translation sums grow at most polynomially. Undifferentiated $G$ factors have modulus at most one; at least one clock in each differentiated term has $\lambda_{\min}\le3d$. This support and coefficient estimate is applied *before* (1). The growing-degree trace is never part of the polynomial mark in (1). [Original global-ghost variation and seam][ghost]

## Original signed normalization and the two independent histories

After Berezin integration each remaining fixed-degree ordered word gives an undivided polynomial mark of uniformly bounded degree per link. In a Pfaffian minor only the spin-color rows at the endpoints of that link can supply link-dependent hopping entries, and the explicit physical link word has fixed length and degree. The [all-period clipping theorem][clip] bounds its absolute integral in units of the signed partition $Z_m$ by a polynomial in $N$, uniformly throughout this mass range for large $N$. Indeed $m\ge-d$ lies above $-b/\beta$ for any fixed $0<b<77/100$ eventually. At fixed source degree $2j$ the cofactor bound costs at most $(\beta/c_b)^j$ times the integral of the clipped vacuum. Products of two independent histories use $Z_m^2$. Real and imaginary components can be bounded separately.

Apply (1) to each undifferentiated polynomial under its own absolute marked probability. The zero polynomial contributes zero. Absorb the polynomial counts and coefficients into the exponent. This gives
$$
 \left|1-Z_{m,\Phi}/Z_m\right|
 +\left|\langle O\rangle_{m,\Phi}-\langle O\rangle_m\right|
 +\frac{|\langle (Q_\xi\Phi)O\rangle_m|
        +|\langle(Q_\eta Q_\xi\Phi)O\rangle_m|}{\langle\Phi\rangle_m}
 \le e^{-cN\log N}.                                                  \tag{3}
$$
Here $\langle\cdot\rangle_m$ uses the original signed vacuum, and the restricted brackets use their own partition. The reverse ghost order has the same bound. For the normalization term take $F$ to be the original oriented vacuum. For the other terms telescope $1-\Phi$ or use the derivative support; division follows since $Z_{m,\Phi}/Z_m$ tends to one and the unrestricted reading is polynomially bounded. The same proof applies to both history factors of each determinant. In the change-of-variables identity (3) estimates the entire *additional* Ward term from differentiating the multiplier. The original variation of the action still occurs.

For the positive current Wronskian matrix $\mathcal W$ in the [physical clock bound, Eq. (1)][clock], restrict to its stated mass interval as well. Its least eigenvalue is at least $c g^4 R^{-17}e^{-64(t-R)/R}$ with $t=N/3$, $g^2=4/\beta$ and the source's $R=2\lfloor c_*\beta^{1/64}/2\rfloor$. Each of its entries uses a fixed number of the preceding Ward rows. Thus (3) also bounds the operator-norm error for its Hermitian part. The inverse lower bound, including its square, costs at most $e^{C N}$ for large $N$. For its scalar evaluation $W$ on the original full-probe vector, the Ward numerator $P$, and the Ward denominator $\widehat\delta$ in the same vacuum units, one obtains
$$
 \left|\frac{P_\Phi}{W_\Phi}-\frac P W\right|
 +\left|\frac{\widehat\delta_\Phi}{W_\Phi}-\frac{\widehat\delta}W\right|
 \le e^{-c' N\log N}.                                                \tag{4}
$$
In particular $W_\Phi>0$ eventually. Equation (4) supplies an absolute tolerance for the signed mass test in Wronskian units. A lower-side sign requires a computed sign and a strict margin for $P_\Phi/W_\Phi$ exceeding that tolerance, or a direct sign theorem. Positivity of the retained vacuum does not determine a mixed-current determinant.

For a fixed finite list of word degrees one can instead take $d=b/\beta$ with $b>0$ sufficiently small that (1) at $u=3d$ has $C_D(1+\beta)u\le1/2$ for the entire list and $b<77/100$. Then the same positive transfer, inverse floor and ordered ghost estimates give (3) with right side $e^{-c_b\beta^{3/2}}$. This version bounds readings in signed-vacuum units. The known Wronskian lower bound is too small to deduce (4) at this larger negative mass. The [necessary mass bound for a surviving odd state][trajectory] also places the physical continuum problem beyond these near-zero comparisons.

## Thermal state and bounded operators on the physical Hilbert space

There is also convergence in trace norm on the full physical gauge–Fock Hilbert space at each common cutoff. This controls bounded observables of arbitrary complexity. Take $T=T_{\rm sp}$ on that Hilbert space, $A=T^{1/2}G T^{1/2}$ and $X=T-A\ge0$. Write $q$ for the single-slice right side of (1) at $u=3d$, with the degree of the vacuum mark. The proof of (1) is conditional on the exterior of that slice: all the other spatial slices and all temporal links can be fixed before the argument. For $j$ distinct slices, repeated conditional integration gives absolute-vacuum probability at most $q^j$ that every one has a low eigenvalue. Conditional independence is not needed. Applying this at all $N$ clocks, cyclicity in the original spin structure gives
$$
 0\le\frac{\operatorname{Tr} X^N}{Z_m}
 =\frac{1}{Z_m}\int p_m e^{-\beta E}
       \prod_{\substack{s\\\mathrm{times}}}(1-G_s)\,dU
 \le\frac{Z_{\rm abs}}{Z_m}\,q^N .                                   \tag{5}
$$
Here $p_m$ is the original oriented Pfaffian and $E$ the Wilson plaquette energy. Let $\|X\|_N=(\operatorname{Tr}|X|^N)^{1/N}$ be the Schatten norm. Since $Z_m=\|T\|_N^N$, (5) bounds $\|T-A\|_N/\|T\|_N$ by $q(Z_{\rm abs}/Z_m)^{1/N}$. The vacuum ratio is bounded by the clipping estimate. At $m\ge0$ in the cap this Schatten bound also has a lower bound $e^{-C N\log N}$ for $d=N^{-2/3}$. Force the cube event of (2) at $u=d$ on every slice in succession. Its conditional lower probability per slice is $e^{-C N\log N}$, the original vacuum is nonnegative, and $1-G_s=1$ on each forced slice. Take the $N$th root in (5).

In an ordered product of $N$ copies of $T$, insert any physical bounded operators of product of operator norms at most one, at the cuts between these factors. Replace each transfer by $A$, preserving every insertion. Telescoping one factor at a time and applying Schatten Hölder bounds the trace-norm difference of the two products divided by $Z_m$ by
$$
 N\frac{\|T-A\|_N}{\|T\|_N}
 \le Nq(Z_{\rm abs}/Z_m)^{1/N}.                                       \tag{6}
$$
Indeed $0\le A\le T$ gives $\|A\|_N\le\|T\|_N$. The empty string gives the same partition estimate. The trace of each bounded string normalized by its own vacuum therefore differs by at most twice (6). All insertions here use this common convention with a spatial multiplier between transfer halves.

For the state at the spatial slice itself put $Y=G^{1/2}$ and $B=YTY$. The identity
$$
 B^N=YT^{1/2} A^{N-1}T^{1/2}Y
$$
and the same Hölder telescope bound $\|B^N-YT^N Y\|_1/Z_m$ by (6), using $T^{1/2}$ in Schatten class $2N$. Also $\|(I-Y)T^{N/2}\|_2^2=\operatorname{Tr}[(I-Y)^2T^N]\le\operatorname{Tr}[(1-G)T^N]$. The latter single-slice integral is at most $Z_{\rm abs}q$. Applying Hilbert–Schmidt Cauchy–Schwarz to $T^N-YT^NY=(I-Y)T^N+YT^N(I-Y)$ yields
$$
 \left\|\frac{B^N}{Z_{m,\Phi}}-\frac{T^N}{Z_m}\right\|_1
 \le 2Nq(Z_{\rm abs}/Z_m)^{1/N}+2\sqrt{q Z_{\rm abs}/Z_m}.            \tag{7}
$$
This is at most $e^{-cN\log N}$ in the shrinking window and $e^{-c_b\beta^{3/2}}$ in the sufficiently small logarithmic window, with adjusted constants. It is a comparison between the original and restricted states on the same finite-cutoff Hilbert space. For arbitrary bounded insertions also at these spatial cuts the independent internal Codex reviewer obtained the direct estimate
$$
 \frac{\|T-B\|_N}{\|T\|_N}
 \le 2\sqrt{\frac{\|X\|_N}{\|T\|_N}} .
$$
Indeed $(1-Y)^2\le1-G$ gives $\|(1-Y)T^{1/2}\|_{2N}^2\le\|X\|_N$. Expand $T-B=(1-Y)T+YT(1-Y)$, use Schatten Hölder at orders $2N,2N$, and telescope as in (6); $\|B\|_N\le\|T\|_N$ by the ideal property. The two families of normalized bounded strings on the original physical Hilbert space are therefore within $4N\sqrt{\|X\|_N/\|T\|_N}$. A source requiring an open static color line across a cut uses (3). A continuum state or nonvanishing physical odd norm along a tuned trajectory remains to be constructed.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/15
[kinetic]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7edf83203d21f2ba98f3566d86c5d56dca80c5e4/n1/research/openai_november_reproduction_20261201/majorana_elimination/marked_kinetic_lower_tail.md
[clip]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7edf83203d21f2ba98f3566d86c5d56dca80c5e4/n1/research/openai_november_reproduction_20261201/majorana_elimination/all_period_clipped_normalization.md
[clock]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7edf83203d21f2ba98f3566d86c5d56dca80c5e4/n1/research/openai_november_reproduction_20261201/majorana_elimination/physical_clock_signed_low_overlap.md
[ghost]: susy_cutoff_boundary.md
[trajectory]: ../../../docs/november-research-choice.md
