# The four-link cost of a large electric representation

Use the [physical transfer and kinetic multipliers of (24)](screening.md) on the unfluxed spatial torus of period $N\ge8$, temporal period $M\ge3$, $\beta=4/g^2\ge4$ and $|m|\le1/2592$. Let $P_l$ project one bond onto spin $l/2$. In the ordinary time trace put $Z=\operatorname{Tr}_{\rm phys}T^M$ and let $Z_{l/2}$ be its counterpart with one static spin $l/2$ at each end of this bond. With $\|\cdot\|_M$ the Schatten norm of order $M$, the following limits are uniform in both periods and signed bare mass:
$$
 \lim_{l/\beta\to\infty}
 \frac{-\log(\|P_lTP_l\|_M/\|T\|_M)}{l\log(l/\beta)}=4,
 \qquad
 \lim_{l/\beta\to\infty}
 \frac{-\log(Z_{l/2}/Z)}{M l\log(l/\beta)}=1 .
 \tag{31}
$$
The limits also hold in operator norm, with the partition root replaced by the ratio of the two transfer norms. These are statements about the high-spin cost per time step at finite spacing.

**Cost of a prescribed seed.** In (25) the kinetic factor divided by its trivial-label value is exactly $e^{-M E_r}$ for internal energy $E_r$. For any $0<\epsilon<1$, bound the logarithm of the multiplicity divided by $M$ by $\epsilon E_r/8+C_\epsilon\beta |I_r|$ using the scalar bounds preceding (26). Stop on the first shell with replacement boundary cost at most $\epsilon E_r/8$. Reserve $\epsilon E_r/8$ for the assignment sum. On this shell $E_r\ge h(1-\delta)^{-\max(r-1,0)}$ with fixed $\delta>0$ depending on $\epsilon$; the volume is at most $C|S|(1+r)^3$. Thus for $h\ge A_\epsilon\beta |S|$ another $\epsilon E_r/4$ pays all volume and shell summation costs. The positive operator cover in (29) now bounds the relative repeated norm of the seed event by $e^{-(1-\epsilon)h}$, absorbing any fixed prefactor with the unused fraction of $\epsilon$.

**Lower bound on the necessary energy.** In any contributing Gauss sector, the six link spins and a Fock spin at most two contain a singlet at each vertex. If the marked bond has doubled spin $l$, the five other labels at either endpoint sum to at least $l-4$. Those ten bonds have distinct far endpoints. At each far endpoint the five further labels sum to at least the incoming label minus four. Each further bond occurs at most twice, and none belongs to the original eleven bonds. The sum of all distinct labels in this fixed seed of at most 61 bonds is at least
$$
 l+(2l-8)+\tfrac12(2l-8-40)=4l-32 .
$$
The Bessel recurrence gives $u_j\ge\log((j+1)!)+j\log(2/\beta)\ge j\log(2j/(e\beta))$, with continuous value zero on the right at $j=0$. Convexity over the seed and monotonicity at total label $4l-32$ bound its energy below by $(4l-32)\log[2(4l-32)/(61e\beta)]$ for sufficiently large $l/\beta$. The sharpened seed estimate gives the lower limit four in (31) upon sending $\epsilon$ to zero.

**A square realizes the cost.** By (27), with physical probability at least $1/2$ the four labels of an elementary square containing the marked bond all lie below $L_0=\lceil C\sqrt\beta\rceil$. Hölder gives $\|P_{\rm low} T P_{\rm low}\|_M\ge\|T\|_M/2$ for this joint event. Detach exactly the four bonds in source and target at form cost $e^{C\beta}$ per step. If the original marked label is $j\le L_0$, add $l-j$ to all four labels. At each corner the new pair of representations contains every original resultant spin with the original multiplicity one: the doubled interval starts at the same absolute difference, has the same parity and increases its upper endpoint. Thus every exterior invariant multiplicity survives. At most $L_0+1$ low assignments have the same image and the kinetic cost increases by at most $4u_{l+L_0}$. It follows that for $l\ge L_0$
$$
 \frac{\|P_lTP_l\|_M}{\|T\|_M}
 \ge \frac{e^{-C\beta-4u_{l+L_0}}}{2(L_0+1)^{1/M}} .
$$
Since $u_n\le n\log(1+2(n+1)/\beta)$, division by $l\log(l/\beta)$ gives the upper limit four, uniformly also when $\beta$ varies.

**The static pair.** Enclose both charged vertices and all incident links in the initial tiles. In the charged numerator decompose the common exterior without the two static factors. Each charged vertex has exterior spin $q\le2$. If $B_v$ is its tensor product of internal legs, the charged multiplicity is at most $\dim(V_q\otimes B_v)\le5\dim B_v$ because it is the multiplicity of $V_{l/2}$ in that tensor product. To compare with the uncharged trace, toggle the input parity on the connecting bond when $l$ is odd, then use the tile heights and replacement of (25). This restores the uncharged parity at precisely the required vertices and preserves the boundary estimates. The sharpened seed proof therefore compares the charged repeated norm to the *uncharged* norm, uniformly in $l$. At a charged endpoint the six incident labels sum to at least $l-4$. Their forced kinetic energy is at least $(l-4)\log[2(l-4)/(6e\beta)]$ when $l/\beta$ is large. This proves the lower limit one.

For the opposite bound, restrict the uncharged central bond to $j\le L_0$ at time-root cost at most two, detach it, and assign label $j+l$ in the charged trace. The Clebsch–Gordan rule gives $V_{j/2}\subset V_{(j+l)/2}\otimes V_{l/2}$ at each end. The map of labels is injective and all exterior multiplicities survive. Hence $(Z_{l/2}/Z)^{1/M}\ge e^{-C\beta-u_{l+L_0}}/2$, proving (31). The finite-period estimates pass to $M=\infty$ since the transfers on each fixed spatial torus are positive trace class.

## Temporal plaquette and original local sources

Write $Q(l)=\operatorname{Tr}_{\rm phys}(T^M P_l)/Z$ for the single-time probability. Hölder bounds it above by the repeated norm ratio in (31). The two Bessel bounds above give $u_l/[l\log(l/\beta)]\to1$ uniformly at large $l/\beta$. For every $0<\epsilon<1$ the sharp upper tail therefore gives
$$
 \mathbb E_Q e^{(4-\epsilon)u_l}\le e^{C_\epsilon\beta}.
 \tag{32}
$$
Indeed below $A_\epsilon\beta$ use $u_l\le C_\epsilon\beta$ and above it reserve a strictly positive fraction of $l\log(l/\beta)$ for summation. The square construction gives a lower bound on the repeated mark; (32) uses only its upper bound.

Let $W$ be one temporal plaquette, $k_\beta(W)=\exp[\beta(\operatorname{tr}W/2-1)]$ and $dW$ Haar probability. Replacing just its Wilson factor by the spin-$l/2$ component $(l+1)\lambda_l\chi_{l/2}$ inserts $P_l$ once. Here $\chi_{l/2}$ is the character of spin $l/2$. Gauge invariance makes the marginal central. Character orthogonality thus gives its original signed density
$$
 k_\beta(W)\sum_{\substack{l\ge0\\\mathrm{spins}\ l/2}}
      \frac{Q(l)}{(l+1)\lambda_l}\chi_{l/2}(W),\qquad
 \int k_\beta(W)\sum_{\substack{l\ge0\\\mathrm{spins}\ l/2}}
      \frac{Q(l)\chi_{l/2}(W)}{(l+1)\lambda_l}\,dW=1 .
 \tag{33}
$$
After division by $\lambda_l$ the tail retains any exponent $3-\epsilon$ in units $l\log(l/\beta)$, up to $\lambda_0^{-1}$. Since $|\chi_{l/2}(W)|\le(l+1)\|W\|^l$ on $SL(2,\mathbb C)$, the series converges normally there with bounds uniform in volume at fixed $\beta$. The single-plaquette sign close to the identity and the extension with separated physical insertions are derived in the [static-pair and mixed-source review](static_review.md).

For a fixed real polynomial $p$ in $x=\operatorname{tr}W/2$, insertion of $p(x)$ in the original trace gives a diagonal observable on the kinetic slice. On spin $l/2$ its value is $\int k_\beta(W)p(x)\chi_{l/2}(W)dW/[(l+1)\lambda_l]$. Call this observable $D$. The [angular source calculation](static_marginal_audit.md) gives on $l\le A\beta$ the bound $|D-p(1)|\le C_{p,A}(\beta^{-1}+l(l+2)/\beta^2)$, and a polynomial in $1+l/\beta$ bounds it on the complement. By (27) and the second moment, in the physical state $\rho=T^M/Z$,
$$
 \operatorname{Tr}\rho|D-p(1)|+\operatorname{Tr}\rho|D-p(1)|^2\le C_p/\beta .
$$
For any bounded physical slice insertion $X$ at fractional time separation $0\le s\le1$, this gives
$$
 |\operatorname{Tr}[\rho^s(D-p(1))\rho^{1-s}X]|
 \le C_p\|X\|\,\beta^{-1/2-\min(s,1-s)} .
 \tag{34}
$$
At $s=0,1$ use Hilbert–Schmidt Hölder with the second moment. At $s=1/2$ the sign decomposition bounds the trace norm by the absolute first moment. For the intervening fractions apply the three-lines inequality in trace norm, first truncating the real multiplier and then using its squared thermal moment to pass to the limit. In particular $X$ may be the exact relative two-row coherent insertion of a gauge-invariant gluino bilinear. For a real polynomial of all four quaternion coordinates of $W$, conjugacy averaging reduces its vacuum expectation to that of a polynomial in $x$, giving error at most $C_p/\beta$ from its identity value. Estimates (32)–(34) concern dimensionless cutoff fields. The renormalized supersymmetric Ward cancellation is still required.

[Independent sharp-rate proof](sharp_review.md) · [Static and mixed-source proof](static_review.md) · [Radial and contact audit](static_marginal_audit.md) · [Finite replay](verify_static.py)
