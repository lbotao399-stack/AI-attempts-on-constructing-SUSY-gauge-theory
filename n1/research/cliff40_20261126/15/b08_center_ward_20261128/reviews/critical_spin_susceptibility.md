# Minority temporal-spin susceptibility at the shifted Wilson decay rate

Issue 149, B08.3.4. At the original positive endpoint $m=1/2592$, put $d=1/(4\beta)$ and $k=\log(1+m+d)$, with $\beta=4/g^2$ on the running family. Write $G_{\sigma,22}(u)$ for the electric clover diagonal in plus external temporal spin and the magnetic clover diagonal in minus external spin. Both use *negative internal temporal spin*. Put $H=\lfloor N/2\rfloor-1$. In the unrestricted thermal law,
$$
 \sum_{u=3}^{H-1}(1-u/H)e^{ku}G_{\sigma,22}(u)\le C_m g^2,\qquad
 G_{\sigma,22}(N/3+j)\le C_m g^2 N^{-1}e^{-k(N/3+j)}
 \quad(j=0,\pm1).                                                        \tag{1}
$$
More generally the second bound with $N^{-1}$ replaced by $1/u$ holds for $u$ from a fixed disjoint separation through $u\le cN$ for each fixed $c<1/2$, with a $c$-dependent constant. In the positive thermal transfer measure at gap three the near-threshold bound is
$$
 \int_{E\le k+x}dG_{\sigma,22}(3;E)
 \le C_mg^2(x+N^{-1}),\qquad 0\le x\le1 .                              \tag{2}
$$
Here $E$ is the signed transfer energy, retaining both orientations.

## Critical conjugation on the original gauge field

Let $J=\{1,\ldots,H\}$, $\phi(t)=k\min(t,N-t)$, and $D_\phi=e^\phi D_m e^{-\phi}$ with the original antiperiodic seam. On the event that every spatial Wilson half-Laplacian $W_t$ dominates $dI$,
$$
 \operatorname{Re}D_\phi\ \ge\ 2\sinh(k)\,1_J\Pi_-,\qquad
 \|1_J\Pi_- D_\phi^{-1}\Pi_-1_J\|\le [2\sinh(k)]^{-1}.                \tag{3}
$$
Here $\Pi_-=(I-\gamma_0)/2$ acts on the internal gluino. Indeed the spatial block of $\operatorname{Re}D_m$ before the two temporal hops is $(1+m)I+W_t$. The forward hop on $\Pi_-$ from row $t$ to column $t+1$ has positive scalar coefficient $b_t=e^{\phi(t)-\phi(t+1)}$ multiplying a unitary transport. Its real quadratic form is bounded in magnitude by $b_t/2$ times the sum of the two projected endpoint squares. Thus the diagonal cost at site $t$ is at most $(b_t+b_{t-1})/2$ on $\Pi_-$ and $(b_t^{-1}+b_{t-1}^{-1})/2$ on $\Pi_+$. Everywhere both are at most $e^k=1+m+d$. On $J$ the first is precisely $e^{-k}$. This proves the form inequality. For $f=1_J\Pi_-f$ and $v=D_\phi^{-1}f$ it gives $2\sinh(k)\|1_J\Pi_-v\|^2\le\operatorname{Re}(v,f)\le\|1_J\Pi_-v\|\|f\|$, proving the second statement. Invertibility follows from similarity to the original massive operator. At $d=0$ this fieldwise result holds without a spatial event. The [exact Wilson check](check_critical_spin_susceptibility.py) reconstructs the full biased Hermitian form as a diagonal remainder and positive weighted edge squares on a nonflat antiperiodic six-sheet field, then solves a projected source exactly.

## Removal of exceptional slices under the critical weight

Let $K$ count the bad spatial slices. The [uniform conditional slice bound and arc expansion](../physical_period/positive_endpoint_slice_shift.md#spatial-curvature-on-one-time-slice) give a conditional bad probability bounded by $p_N=N^3e^{-c\beta^{3/2}}$ and the following pointwise estimate. Set $a=1+m$, $r=(a+d)/a$. For $0\le u\le N/2$ every one-history bare two-clover entry $C(u)$ satisfies
$$
 e^{ku}|C(u)|\le C_m r^K .
$$
Indeed the direct arc crosses $u-O(1)$ distinct sheets and the complementary arc crosses $N-u-O(1)$; each good sheet contributes $r^{-1}$ to the fieldwise temporal-word bound. The free factors are $a^{-u}$ and $a^{-(N-u)}$, respectively. The marked clover-vector norms are bounded uniformly on every field and the omitted sheets cost at most a fixed power of $r$. Conditional iteration gives $\mathbb E\prod_{t\in S}1_{\rm bad}(t)\le p_N^{|S|}$ for distinct slices, hence
$$
 \mathbb E[1_{K>0}r^K]\le \mathbb E[K r^K]
 \le N r p_N[1+(r-1)p_N]^{N-1}.
$$
This costs $O_m(N^{-A})$ for every fixed $A$ on the running family. Thus even a sum of $N$ critically weighted marked entries on the exceptional event is $O_m(N^{-A})$ for every fixed $A$.

## The signed clovers in the time sum

On each sheet in $J$ take the $N^{-3/2}$-normalized original clover source in the specified plane and external projection, with no temporal phase, and zero elsewhere. Call its spin-column matrix $\Phi$. Its range is in $1_J\Pi_-$ by the electric and magnetic Clifford rules. Its expected squared Hilbert–Schmidt norm is at most $C_m H g^2$ by the [source identity and physical clover second moment](physical_matsubara_spin_gram.md#the-original-spacetime-sources). By (3),
$$
 H^{-1}\big|\mathbb E[1_{K=0}\operatorname{Tr}(\Phi^*D_\phi^{-1}\Phi)]\big|\le C_mg^2 .
$$
Translation invariance of the good event allows each pair of sheets in $J$ to be moved together. For positive separation $u$ its contribution after division by $H$ is $(1-u/H)e^{ku}\sigma G_{\sigma,22}(u)$ on the good event; the two blade maps have the original coherent-adjoint sign $\sigma$. Every backwards separation $-u$ carries $e^{-ku}$ and its absolute normalized expectation before that factor is at most $C_mg^2$ by $\|D_m^{-1}\|\le1/m$ and Cauchy–Schwarz on the endpoint source norms. The same estimate covers $u=0,1,2$ at bounded weight. Restore the exceptional event in the forward terms by the preceding estimate and multiply by $\sigma$. For $u\ge3$ the full thermal terms are nonnegative by the [original disjoint transfer representation](positive_endpoint_frequency.md#the-matching-lower-rate). This proves the susceptibility in (1).

The function $e^{ku}G_{\sigma,22}(u)$ is convex on disjoint separations by its positive integral of $e^{-u(E-k)}$. For $u\le cN$, $c<1/2$, average on a symmetric integer interval about $u$ of length bounded below by a $c$-dependent constant times $u$ and lying where $1-v/H$ is bounded below. Convexity and the time sum give the pointwise assertion of (1), enlarging the constant for the first bounded separations. For (2), keep $E\le k+x$ in the transfer representation from gap three and $3\le u\le H/2$ in the same sum. Each such term contains at least $e^{3k}e^{-(u-3)x}$ times that band's mass. The sum of these factors, including the triangular weight, is bounded below by $c_m/(x+N^{-1})$, proving (2).

## A centered residual with the same susceptibility

In the [four-time source filter](positive_threshold_transfer_filter.md) subtract the scalar $Q_\sigma(1-e^{M-k})$ from its multiplier. This changes the source coefficient by $O_m(\beta^{-1})$ and makes the translated polynomial vanish at transfer energy $k$. Its mesoscopic limits (2)–(3) in that note persist: $L^3/\beta\to0$ on the stated window, and the tilted moment proof also bounds the weighted one-step error. On the physical band its magnitude is still $O_m(1/L)$, as required for (4)–(5) there.

The resulting squared residual obeys (1)–(2) with the upper endpoint $H-1$ in the time sum reduced by six for the fixed unit-step stencil. To see this, the translated dominant squared norm is a finite sum of $G_{\sigma,11}(u+j)$, $0\le j\le6$. After multiplication by $e^{ku}$ the coefficients of the $e^{k(u+j)}G_{\sigma,11}(u+j)$ terms are those of a squared polynomial having a double zero at one. They sum to zero and their first moment is zero. Summation against the linear weight $1-u/H$ therefore cancels every interior contribution. Each of the boundedly many boundary terms is at most $C_m g^2$: on good fields the two arc bounds with $K=0$ retain the two endpoint norms, whose product has expectation $O_m(g^2)$, and the bad fields have the preceding negligible error. The squared filtered dominant term thus has bounded susceptibility. The squared norm of the difference with the minority source is bounded by twice the sum of their squared norms in the positive transfer measure. The convexity and band arguments apply to this fixed residual as well. These absolute bounds leave open the ratio to the dominant plane at the prescribed physical gap.

## The actual negative test mass

Let $u_0=4803/10000$, $0\le b<u_0$ and $-b/\beta\le m\le0$. Write $G(u)=v^*G_\sigma(u)v$ for either spin and any unit combination $v$ of the two original planes. For each fixed $0<c<u_0-b$ the physical family satisfies
$$
 \sum_{u=3}^{H-1}(1-u/H)e^{cu/\beta}G(u)=o(\beta g^2),\qquad
 G(N/3+j)=o(\beta g^2/N)e^{-c(N/3+j)/\beta}.                          \tag{4}
$$
The estimates are uniform in $m,\sigma,v$. They include $m=-12/(25\beta)$ for every $c<3/10000$. In (2) the same proof gives $o(\beta g^2)(x+1/N)$ for this full plane combination at $E\le c/\beta+x$.

Choose $c_1$ strictly between $c$ and $u_0-b$. At the larger temporal slope $c_1/\beta$ the time sum in (4) is $O(\beta g^2)$. Indeed on the event of no defective four-dimensional Neumann box, $\operatorname{Re}D_m\ge (u_0-b)/\beta$. The periodic tent conjugation costs at most $e^{c_1/\beta}-1$, leaving a positive multiple of $\beta^{-1}$. Its inverse on the full source costs $C\beta$. The good-event Pfaffian is positive, and the squared norm of the original combined clover on $J$, in signed-vacuum units there, is at most $CHg^2$ by the [absolute-law local Maxwell comparison](physical_matsubara_spin_gram.md#the-original-spacetime-sources).

On the exceptional event the [bordered cofactor estimate (2)–(4)](../physical_period/signed_temporal_decay.md#removing-the-mass-corrections-in-a-bordered-determinant) controls each normalized forward absolute entry after bias by $C\beta\exp(Cu_0 V_{\rm bad}/\beta)$ in auxiliary-vacuum units. Here $V_{\rm bad}$ is the total number of defective sites; the endpoint vectors are bounded on each field. The same bound without bias covers contact and backwards entries. The fixed rate margin above $c_1$ permits the positive kinetic and mass budgets in that estimate. The joint defect probability is bounded by $e^{-c_2 V_S}$ for any prescribed set of boxes of total volume $V_S$, each individual box having volume at least $c_3\beta^2$. Expanding the exponential moment with one box required defective gives a bound $O(N^{-A})$ for every fixed $A$ on its exceptional contribution. This absorbs all $O(N)$ displacements and the comparison of auxiliary and physical signed vacua. For the full backwards entries with $3\le u\le H$, antiperiodicity gives $v^*G_\sigma(-u)v=-v^*G_\sigma(N-u)v$, whose magnitude is the positive quadratic form at $N-u$. Convexity from the two fixed disjoint endpoints bounds these by $Cg^2$. Their backwards time weights sum to $O(\beta)$. Each of the boundedly many contacts costs $O(\beta g^2)$ on the good event. The triangular source calculation now gives the claimed larger-slope bound for all spins and plane vectors.

For fixed disjoint $\ell$, $G(u)$ on $[\ell,N-\ell]$ is bounded by the larger of its two endpoint values. The [uniform fixed-gap massless Wilson–Maxwell limit](subpole_projected_spectrum.md#passing-the-band-to-the-physical-measure) at either end bounds the limit superior of this maximum divided by $g^2$ by $C\ell^{-4}$ for large $\ell$, from the radial density $O(r^3)$. Given $T>0$, separate the sum at $T\beta$. The finitely many terms below $\ell$ contribute $O_\ell(g^2)$. The middle contributes at most $e^{cT}T\beta g^2(C\ell^{-4}+o_\ell(1))$. The tail is at most $C\beta g^2e^{-(c_1-c)T}$ by positivity and the larger-slope estimate. Divide by $\beta g^2$, take the large-period limit, then send $\ell$ and $T$ successively to infinity. This proves the first assertion of (4). Convexity and the positive band restriction used in (1)–(2) give the others.

## Moments of the actual Fourier rows

For each nonnegative fixed integer $j$, on the lifted cell $-N/2<l\le N/2$ the two projected matrices satisfy
$$
 \sum_l |l|^j\|G_\sigma(l)\|=o_b(\beta^{j+1}g^2).                      \tag{5}
$$
For $3\le l\le H/2$ use $l^j\le C_{b,j}\beta^j e^{cl/\beta}$ in (4). From $H/2$ to the midpoint the signed two-row exponential bound absorbs every fixed power of $N$. The opposite-time pieces obey the same estimate by Wilson $\gamma_5$-hermiticity: reversing the inverse exchanges ends and conjugates by $\gamma_5$, both bivectors commute with $\gamma_5$, and it exchanges temporal projectors. Thus $G_\sigma(-l)=-G_{-\sigma}(l)^*$ including the coherent spin sign.

For the finitely many contact terms the $\sqrt\beta$ bound on a single-sheet compression suffices. On the good fields $\operatorname{Re}D_m\ge \theta W+\eta/\beta$ with $\theta,\eta>0$. For a vector supported on one sheet, its quadratic form against $(\theta W+\eta/\beta)^{-1}$ is bounded by $C_b\sqrt\beta$ times its squared norm. Indeed the scalar heat kernel dominates each covariant spatial-transport block in norm by the random-walk expansion. Its spatial sum at equal time is the one-dimensional periodic return kernel, bounded by $C[(1+s)^{-1/2}+1/N]$ at heat time $s$ by its Fourier cosine spectrum. The spatial Schur bound followed by integration against $e^{-\eta s/\beta}$ gives $C_b(\sqrt\beta+\beta/N)$. The inverse of $D_m$ between two such rows obeys the same bound by accretive congruence and Cauchy–Schwarz. Their expected clover norm product is $O(g^2)$ on the positive good set. Exceptional undivided entries are superpolynomially small as above. Thus each contact costs $O_b(\sqrt\beta\,g^2)=o_b(\beta g^2)$, proving (5) also for $j=0$. In particular the physical zero-spatial-momentum Fourier matrix tends to zero in unscaled norm, uniformly over all fermionic frequencies and the mass strip.

At $p_N=\pi/N$ use the [exact two-spin Fourier dictionary, (5)–(6)](physical_matsubara_spin_gram.md#negative-test-and-the-fully-periodic-comparison), writing $h$ for the plus full plane combination and $f$ for the plus electric diagonal minus the plus magnetic diagonal. The real rows, the superpolynomial equality of the unphased diagonal sums, and (5) give
$$
 |\operatorname{Im}h|+|\operatorname{Im}f|=o_b(|p_N|\beta^2g^2),
 \qquad |\operatorname{Re}f|=o_b(p_N^2\beta^3g^2).
$$
Since $|h|\ge c_bg^2$, the relative determinant correction $\operatorname{Re}(\bar h f)/|h|^2$ is $o_b(p_N^2\beta^4)$. The original Fourier numerator is $-2i\sin^2 p_N\operatorname{Im}(\bar h f)$, so its quotient by the original Fourier determinant is $o_b(\beta^2/N^2)$.

The same estimates hold simultaneously at every fermionic $p$ with $0<|p|\le A/\beta^2$, for each fixed $A$. Indeed $|e^{-ipl}-1|\le|pl|$ and $1-\cos(pl)\le (pl)^2/2$ use the same moment constants; $|p|\ge\pi/N$ absorbs the unphased seam error. Throughout this growing set of modes the determinant divided by $2i\sin(p)|h|^2$ tends uniformly to one and the Fourier quotient is $o_b(p^2\beta^2)$. At $|p|\le A/(\beta\sqrt N)$ even $N$ times that quotient converges uniformly to zero. This set has $A\sqrt N/(\pi\beta)+O(1)$ signed fermionic modes. These are two independently integrated Fourier products at the negative test. The target Ward products are evaluated at a single time separation.
