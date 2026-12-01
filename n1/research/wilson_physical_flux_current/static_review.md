# Independent review of an arbitrary adjacent static pair

**Signed by OpenAI Codex, independent reviewer.** On the unfluxed spatial $N^3$ Wilson–Majorana torus with $N\ge8$, temporal period $M\ge3$, $\beta=4/g^2\ge4$ and $|m|\le1/2592$, insert static spin $s$ at each end of one fixed spatial bond. Let $Z_s$ denote the ordinary Gauss-invariant trace with these two additional static representations, and $Z$ the uncharged trace. The doubled static label $2s$ may be any nonnegative integer. With the original one-bond costs $u_l=\log(\lambda_0/\lambda_l)$ and $(x)_+=\max(x,0)$,
$$
 (Z_s/Z)^{1/M}\le \exp\!\left[C\beta-c u_{\lfloor(2s-4)_+/6\rfloor}\right].
$$

**Exterior block comparison.** Start with the tiles of both endpoint sites and their face-neighbor tiles. All six spatial bonds at each charged vertex are now internal. Grow this bounded seed in the tile graph as in [the screening argument, Eqs. (24)–(26)](screening.md). At each radius $r$, detach its internal bond set $I_r$ in both the charged and the uncharged trace. Decompose the common exterior *without the two static factors* into site charges $q_v$. At the charged vertices $q_v\le2$ because only the original Fock modes transform there. If $B_v$ denotes the tensor product of the incident internal edge representations, the source multiplicity at a charged vertex is
$$
 \dim\operatorname{Inv}(V_{q_v}\otimes V_s\otimes B_v)
 =\dim\operatorname{Hom}(V_s,V_{q_v}\otimes B_v)
 \le 5\dim B_v .
$$
Thus the product of multiplicities in an allowed charged assignment is bounded by $25\prod_{e\in I_r}(1+l_e)^2$ uniformly in $s$. The singlet constraint also gives $2s\le 2q_v+\sum_{e\ni v}l_e\le4+6\max_{e\ni v}l_e$, so the innermost box energy $E_0$ is at least $u_{\lfloor(2s-4)_+/6\rfloor}$. The floor can equally be replaced by a ceiling.

To construct an uncharged assignment, delete both static factors and, if $2s$ is odd, toggle the input parity on the marked connecting bond. This changes the sum of incident parities precisely at its two ends and restores the uncharged parity rule everywhere. Use these new parity bits in the tile replacement with its original heights $H\ge2+\max q_v$. The polygon proof uses only the three comparable intra-tile edges, unchanged exterior spins and the adjusted parity; it remains valid for both integer and half-integer $s$. Every boundary vertex is uncharged. The replacement energy is at most $C\beta |I_r|+C E_{\partial,r}$ independently of $s$.

For a fixed charged label assignment projector $P$, let $T_s$ be the original transfer in the charged Hilbert space and $T$ its uncharged counterpart. Comparing to that uncharged replacement *in the same exterior block*, summing the blocks and undoing the two detachments yields, with the Schatten norm of order $M$,
$$
 \frac{\|T_s^{1/2}P T_s^{1/2}\|_M}{Z^{1/M}}
 \le \exp[C\beta (1+r)^3-3E_r/4+C E_{\partial,r}] .
$$
The denominator here is uncharged even though the mark is charged. Finite unions of commuting assignment projections are bounded by their sum. Schatten monotonicity after congruence and the triangle inequality thus sum this estimate over a cover in the charged Hilbert space. For $E_0\ge h\ge A\beta$ the first-good-radius summation in (24) bounds the resulting norm ratio by $Ce^{-ch}$. For $E_0\le A\beta$ use the fixed innermost radius only, $E_{\partial,0}\le A\beta$, and $\sum_{l\ge0}e^{-u_l/4}\le C\beta$ on its bounded number of edges. The contribution costs at most $e^{C_A\beta}$. If the Gauss-forced cost exceeds $A\beta$, the high-energy cover already covers the entire charged identity; otherwise sum the two covers. Their left side for the identity is $\|T_s\|_M/Z^{1/M}$. Increasing $C$ in the low-cost case proves the displayed bound, with no factor depending on $s$ or the periods.

**A single temporal plaquette.** Let $k_\beta(U)=e^{\beta(\operatorname{tr}_{\bf2}U/2-1)}$ be its Wilson factor on $SU(2)$. Define the signed cavity measure by deleting this one factor, retaining that plaquette's holonomy as the measured variable, integrating the remaining original gauge–fermion weight and dividing by the undeleted $Z$. The measure is central by gauge invariance. Let $Q(l)$ be the uncharged electric label probability on the corresponding kinetic bond. Replacing this one plaquette kernel by its Peter–Weyl summand $(l+1)\lambda_l\chi_{l/2}$ inserts exactly the one-time bond projector, hence its cavity character integral is
$$
 a_l=\frac{Q(l)}{(l+1)\lambda_l}\ge0.
$$
The [one-bond charged comparison before rotating time](tube_review.md) reads $Q(l)\le e^{C\beta}(\lambda_l/\lambda_0)(Z_{l/2}/Z)^{1/M}$. Combining gives
$$
 (l+1)a_l\le\lambda_0^{-1}
  \exp[C\beta-c u_{\lfloor(l-4)_+/6\rfloor}].
$$
For $l\ge A\beta$ with a sufficiently large absolute $A$, the given Bessel lower and upper estimates imply $u_{\lfloor(l-4)/6\rfloor}\ge c_1 l\log(l/\beta)\ge c_2 u_l$, with positive absolute constants. Therefore for some $\epsilon>0$, $\mathbb E_Q e^{(1+\epsilon)u_l}\le e^{C\beta}$. Indeed for $l\le A\beta$ use $u_l\le C_A\beta$, and above it sum $Q(l)\le e^{C\beta-u_l-c u_{\lfloor(l-4)/6\rfloor}}$ after reserving half the extra suppression.

The real characters are orthonormal for Haar probability and span a dense subspace of continuous class functions. It follows that the cavity measure has Haar density
$$
 f(U)=\sum_{l\ge0} a_l\chi_{l/2}(U),\qquad
 \lambda_0 f(1)=\mathbb E_Q e^{u_l}\ge1 .
$$
The series converges absolutely and uniformly. Each character is positive definite, making $f$ positive definite and $|f(U)|\le f(1)$. This property is also inherited by the original normalized signed density $k_\beta f$, since $k_\beta$ has nonnegative character coefficients. Its Haar integral is one.

For $g\in SL(2,\mathbb C)$ the spin-$l/2$ character is the trace of $\operatorname{Sym}^l(g)$, so $|\chi_{l/2}(g)|\le(l+1)\|g\|^l$ in the fundamental Hilbert norm. For every $t\ge0$ the character series converges normally on $\|g\|\le e^t$, uniformly in both periods and the allowed signed masses, with
$$
 \sup_{\|g\|\le e^t}|f(g)|\le e^{C_t\beta}.
$$
Indeed $tl-c_1 l\log(l/\beta)\le-l$ for $l\ge A_t\beta$, and the remaining $O_t(\beta)$ terms each cost $e^{C_t\beta}$ using $\lambda_0^{-1}\le C\beta^{3/2}$. The original density has the same entire extension and type of bound because $|k_\beta(g)|\le e^{\beta(e^t-1)}$ there. In particular the real class densities are analytic uniformly in volume at each fixed coupling.

**Positivity near the identity.** The cavity's normalized positive character weights are
$$
 b_l=(l+1)a_l/f(1)=\frac{Q(l)e^{u_l}}{\mathbb E_Q e^{u_l}}.
$$
Use $\lambda_0 f(1)\ge1$ in the preceding coefficient bound and increase $A$ once more. For $l\ge A\beta$ obtain $b_l\le e^{-c l\log(l/\beta)}$. Below that threshold $\sum_l b_l=1$ bounds every fixed moment. Consequently $\sum_l b_l (1+l)^k\le C_k\beta^k$ for fixed integer $k\ge0$. This bounds each fixed-order product of unit left-invariant derivatives of $f$ by $C_k\beta^k f(1)$ in the supremum norm (in the fundamental operator-norm convention). For class angle $\theta$ with eigenvalues $e^{\pm i\theta}$, the weights $-l,-l+2,\ldots,l$ have mean square $l(l+2)/3$. Thus
$$
 0\le 1-\frac{f(U)}{f(1)}
 \le\frac{\theta^2}{6}\sum_{l\ge0}l(l+2)b_l
 \le C\beta^2\theta^2 .
$$
In particular $f(U)\ge f(1)/2$ on $|\theta|\le c/\beta$, and $k_\beta(U)f(U)>0$ there. Global pointwise positivity of either real density does not follow from positive definiteness.

## Temporal polynomial and time-separated physical insertions

Let $t=\operatorname{tr}_{\bf2}U/2$ and let $p(t)$ be a fixed polynomial. In a central kernel expanded as $\sum_{l\ge0}(l+1)f_l\chi_{l/2}$, multiplying by $t$ replaces the coefficients by
$$
 (P f)_l=\frac{l+2}{2(l+1)}f_{l+1}+\frac{l}{2(l+1)}f_{l-1},
$$
where the last term vanishes at $l=0$. This follows from the fundamental-character tensor product and its boundary at spin zero. The matrix $P$ has nonnegative entries and row sums one. Since $\partial_\beta k_\beta=(t-1)k_\beta$, $(P-I)\lambda=\partial_\beta\lambda$. The insertion of $p(t)$ in the temporal kinetic kernel is therefore the diagonal bond operator with eigenvalue $A_l=(p(P)\lambda)_l/\lambda_l$. For $q(t)=[p(t)-p(1)]/(t-1)$ the centered eigenvalue is exactly
$$
 A_l-p(1)=\frac{(q(P)\partial_\beta\lambda)_l}{\lambda_l}.
$$
For fixed $A$, bounded $|j-l|\le\deg p$, and $l\le A\beta$, the adjacent Bessel estimates bound $\lambda_j/\lambda_l$ by a constant depending only on $A,p$. On all labels the same ratio grows at most polynomially in $1+l/\beta$. The [Wilson derivative bounds (8)](../wilson_signed_electric_flux/README.md) give $|\partial_\beta\log\lambda_j|\le C[\beta^{-1}+(j+2)^2/\beta^2]$ by rationalizing the square root and using the lower bound $-2/\beta$. Since each step of $P$ moves at most one label, this proves
$$
 |A_l-p(1)|\le C_{A,p}\big[\beta^{-1}+l(l+2)/\beta^2\big]\quad (l\le A\beta)
$$
and a fixed polynomial bound in $1+l/\beta$ on all labels. With $\rho=T^M/Z$ for the physical transfer, write $D=A-p(1)I$. The screened second moment $\mathbb E_Q[l(l+2)]\le C\beta$ and the tail for $l>A\beta$ give for every fixed real $k\ge1$,
$$
 \operatorname{Tr}(\rho |D|^k)\le C_{k,p}/\beta .
$$
On the clipped range $|D|$ is bounded and its first moment has this estimate; outside it every fixed polynomial moment of $l$ is exponentially small after choosing $A$ sufficiently large. This proof gives an absolute first moment of order $1/\beta$ and a thermal root-mean-square of order $1/\sqrt\beta$.

For a bounded, gauge-invariant insertion $X$ at relative time fraction $s\in[0,1]$, one has
$$
 |\operatorname{Tr}(\rho^s D\rho^{1-s} X)|
 \le C_p\|X\|\,\beta^{-1/2-\min(s,1-s)} .
$$
At the endpoints, Hilbert–Schmidt Hölder bounds the trace norm by $(\operatorname{Tr}\rho |D|^2)^{1/2}$ since $D$ is normal. At the midpoint, split $D$ into the two half-powers of $|D|$ and its commuting polar contraction to bound the trace norm by $\operatorname{Tr}\rho |D|$. Interpolating $\rho^z D\rho^{1-z}$ in trace norm on the two half strips proves the displayed exponent: boundary imaginary powers act on the outside. One can first clip $D$ spectrally; the endpoint quadratic bound then passes to the limit. This includes a gauge-invariant coherent gluino bilinear at another slice whose centered source $X$ is bounded by the uniform half-conjugation estimate. A single odd gluino row with this even plaquette has zero trace by fermion parity.

More generally let $a,b$ be the fractional powers of $\rho$ immediately adjacent to $D$ among finitely many bounded insertions; other fractional gaps account for the rest of the unit thermal period. Put $a'=\min(a,1/2)$, $b'=\min(b,1/2)$ and $\gamma=a'+b'>0$. Take out these two powers next to $D$. The Araki–Lieb–Thirring trace inequality at exponent $1/(2a')\ge1$ gives
$$
 \|\rho^{a'}|D|^{a'/\gamma}\|_{1/a'}
 \le(\operatorname{Tr}\rho |D|^{1/\gamma})^{a'} .
$$
The corresponding bound holds on the right with $b'$, and zero exponents are omitted. Insert the polar contraction, then use Hölder with both these factors, the remaining thermal powers at reciprocal exponents and all bounded insertions in operator norm. The resulting centered mixed trace costs at most $C_{p,\gamma}\beta^{-\gamma}$ times the product of the bounded probe norms. For this version $\gamma$ should be uniformly bounded away from zero for a uniform constant as the cutoff changes. For a *single* possibly unbounded physical probe with both thermal endpoint quadratic norms bounded, spectral Cauchy–Schwarz instead gives $C_p/\sqrt\beta$ times the larger probe quadratic norm's square root for every $s$. Bounds for the two individual currents alone do not give a thermal quadratic bound on their product.

**Holomorphy with external insertions.** The [detached single-bond tube inequality](tube_review.md) before the single-time Hölder step bounds
$$
 \frac{\|T^{1/2}P_l T^{1/2}\|_M}{\|T\|_M}
 =\frac{\operatorname{Tr}[(P_l T P_l)^M]^{1/M}}{Z^{1/M}}
 \le e^{C\beta}\frac{\lambda_l}{\lambda_0}
   e^{-c u_{\lfloor(l-4)_+/6\rfloor}} .
$$
Here $P_l$ is the physical one-bond label projector. For bounded physical probes located away from the measured kinetic insertion, let $Q_X(l)$ be the normalized ordered trace with that one $P_l$ inserted. If the adjacent transfer powers on either side of $P_l$ are each at least $1/2$, extract these half steps on its two sides. The positive factor $T^{1/2}P_lT^{1/2}$ now consumes one Schatten-$M$ slot. For every remaining unmarked power $T^r$, use the Schatten exponent $M/r$, giving $\|T^r\|_{M/r}=Z^{r/M}$. Each bounded probe at a thermal boundary uses operator norm. Thus $|Q_X(l)|$ is bounded by the last right side times the product of the probe norms. The argument also admits full marked steps $W_i$ in place of individual $T$ steps, multiplying the bound by $\prod_i\|W_i\|_M/Z^{1/M}$, where the division is per factor. The marks must be the original disjoint insertions, and sufficient adjacent unmarked time must remain to extract the two half steps around $P_l$. No absolute value is taken inside a four-dimensional Pfaffian.

When the probes define an actual spacetime insertion, its signed (or complex) central plaquette cavity marginal has character coefficients $Q_X(l)/[(l+1)\lambda_l]$ by the same single-mark identity. For abstract physical operators for which only a transfer trace is specified, these coefficients define the corresponding central density by their convergent character series. The preceding bound gives normal convergence on $SL(2,\mathbb C)$ with the same $e^{C_t\beta}$ bound on $\|g\|\le e^t$, multiplied by the probe norm factors. In particular, for a fixed number of nonoverlapping original canonically scaled current or curvature–gluino steps, [the Schatten compression proof](screening.md) bounds each $\|W_i\|_M/Z^{1/M}\le C\sqrt\beta$. The kinetic term uses $\|J P_l\|\le Cl$ on its own bond, the cutoff $L=C\beta$, and the exponential high-label marked norm; this use of Schatten norms does not require a bounded bare generator. Fixed powers of $\sqrt\beta$ are absorbed by increasing $C_t$. The inserted coefficients may have either sign or be complex. Positivity and the real identity-neighborhood lower bound above apply to the vacuum cavity.
