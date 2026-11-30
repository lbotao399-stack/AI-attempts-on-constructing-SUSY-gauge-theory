# Exact small-price exponent on complete periodic plaquette planes

Issue 149, Wilson–Majorana B08. At any fixed cutoff $N\ge3$, fixed positive Wilson stiffness $\beta$, and $m=1/2592$, select $k>0$ fine plaquettes of one orientation on the four-torus. Let $f$ be the number of parallel coordinate two-tori on which every one of the $N^2$ faces was selected. Write $Y_P=\beta(1-\operatorname{tr}_{\mathbf2}U_P/2)$ for the original Wilson price. In the physical positive vacuum,
$$
 \lim_{\epsilon\downarrow0}
 \frac{\log\Pr\{k^{-1}\sum_{P\text{ selected}}Y_P\le\epsilon\}}
      {\log\epsilon}=\frac{3k-f}{2}.                                   \tag{1}
$$
For all $N^4$ faces of one orientation the exponent is $(3N^4-N^2)/2$. Formula (1) also holds in the positive physical vacuum at any fixed October output prescription. It completes the [partial-plane calculation](positive_mass_plaquette_masks_review.md) at fixed cutoff.

More generally, give each selected face a prescribed central value $\eta_P=\pm I$ and replace $U_P$ by $\eta_P U_P$ in its price. In (1) count in $f$ only the fully selected planes for which the ordered product of their central values is $+I$. The original Wilson and Majorana vacuum weights stay in the underlying probability.

**Haar coordinates on one complete plane.** Use periodic coordinates $i,j\in\{0,\ldots,N-1\}$ in its two ordered positive directions. Tree-gauge every horizontal bond except the last in each row, and every vertical bond on column zero except its last one. Write $A_j$ for the last horizontal bond in row $j$, and $v_{ij}$ for the vertical bonds, so $v_{0j}=I$ at $j<N-1$ and $v_{0,N-1}=B$. In product Haar these free links are independent Haar variables: conditioning on the tree links, all other original links undergo fixed left and right translations. The prices are invariant under the site rotations used for that gauge.

The first $N-1$ faces of row $j$ have holonomies $p_{ij}=v_{i+1,j}v_{ij}^{-1}$, $i<N-1$. Reading successively along that row replaces its free vertical links by independent Haar $p_{ij}$. Set $P_j=p_{N-2,j}\cdots p_{0j}$; then the last face satisfies
$$
 c_j=p_{N-1,j}P_j=A_j v_{0j} A_{j+1}^{-1}v_{0j}^{-1},\qquad
 c_0 c_1\cdots c_{N-1}=A_0B A_0^{-1}B^{-1}.                          \tag{2}
$$
Here $A_N=A_0$. In the first $N-1$ rows, successively replace $A_{j+1}$ by $p_{N-1,j}=A_jA_{j+1}^{-1}P_j^{-1}$. Inversion and both translations preserve Haar measure. Thus the $N^2-1$ face variables other than $p_{N-1,N-1}$ are independent Haar, also independent of the two Haar windings $A_0,B$. On a partially selected plane translate any unselected face to the last position. All observed face prices there consequently have independent Haar laws. The links used by distinct parallel planes are disjoint.

**The two central commutator probabilities.** Denote the commutator of independent Haar quaternions by $Q=ABA^{-1}B^{-1}$. Write $A=\cos\alpha+u\sin\alpha$ and $B=\cos\theta+v\sin\theta$ with independent unit imaginary directions $u,v$. Their inner product $s$ is uniform on $[-1,1]$, independently of the two class angles, each with density $2\sin^2\alpha/\pi$. The quaternion Euclidean chord obeys
$$
 |Q-I|=|AB-BA|=2\sin\alpha\sin\theta\sqrt{1-s^2}.
$$
For $0\le x\le1$, $\Pr(\sqrt{1-s^2}\le x)=1-\sqrt{1-x^2}$. This probability divided by $x^2$ tends to $1/2$ at zero and is at most one, including for $x>1$ when the probability is one. Since $\mathbb E[1/\sin^2\alpha]=2$, dominated convergence gives
$$
 \lim_{a\downarrow0}a^{-2}\Pr(|Q-I|\le a)=\tfrac12 .
$$
For the other center, take $x=\cos\alpha$, $y=\cos\theta$. Then $|Q+I|^2/4=1-(1-x^2)(1-y^2)(1-s^2)$. Each of $|x|,|y|,|s|$ is at most $a/2$ on $|Q+I|\le a$. After rescaling by $a/2$ the sublevel set tends almost everywhere within the unit cube in each sign to the Euclidean unit ball. The joint density at the origin is $(2/\pi)^2/2$ and is bounded on the cube. Thus
$$
 \lim_{a\downarrow0}a^{-3}\Pr(|Q+I|\le a)
 =\frac18\frac{2}{\pi^2}\frac{4\pi}{3}=\frac1{3\pi}.
$$

**Returning to the physical law.** One Haar face has probability between positive constants times $a^3$ of lying within chord $a$ of either center, by its class-angle density. On a complete plane with $h=N^2$ faces, an upper bound for all its selected chords to be at most $a$ is the probability that the $h-1$ free faces lie in their own balls and the independent commutator lies within $ha$ of the product of the prescribed centers, by (2) and chord subadditivity. For a lower bound require every free face to be within $a/(2h)$ of its center and the commutator within $a/2$ of that product. Solving (2) for the last face and using centrality puts it within $a$ of its assigned center. Thus a complete positive-product plane has chord exponent $3(h-1)+2=3h-1$ and a negative-product plane has exponent $3(h-1)+3=3h$. For partial planes these exponents are three times the number of selected faces. Adding over independent planes gives $3k-f$. Each price is $\beta|U_P-\eta_P|^2/2$. The event in (1) lies between the simultaneous chord events of radii $\sqrt{2\epsilon/\beta}$ and $\sqrt{2k\epsilon/\beta}$, proving its exponent in Haar measure.

At fixed finite cutoff the continuous original massive Pfaffian is strictly positive and has a positive minimum on the compact gauge space, since $\operatorname{Re}D_m\ge mI$ and its orientation is positive. The Wilson density is also bounded above and below by positive constants. The last normalized October link-noise kernel has a finite positive lower bound and finite upper bound at every prediction; averaging over the actual tags and previous normalized steps preserves positive finite bounds for the observation likelihood. Thus the Haar exponent is the same under either of the asserted physical vacuum divisions. The constants in these fixed-cutoff comparisons can depend on $N$, $\beta$, and the prescribed graph. [Massive vacuum and observation bounds](observed_temporal_chain_forests.md)

**A bound uniform in the volume.** For $0<\epsilon\le\beta/2$, in the unrestricted positive physical vacuum the same computation yields
$$
 \left|\log\Pr\!\left\{k^{-1}\sum_{P\text{ selected}}
       \beta(1-\operatorname{tr}_{\mathbf2}(\eta_PU_P)/2)\le\epsilon\right\}
       -\tfrac12(3k-f)\log(\epsilon/\beta)\right|
 \le C_m k[1+\beta+\log(2k)].                                        \tag{3}
$$
Indeed one Haar chord cap has probability bounded between $c a^3$ and $C a^3$ on $0<a\le1$. The two commutator limits give bounds of the same form with powers two and three for their respective caps, uniformly there by monotonicity on any remaining compact interval. The upper polynomial bounds extend to $a>1$ by increasing $C$. All per-face lower radii in a complete plane have the factor $1/(2h)$ with $h\le k$, and the upper commutator radii a factor $h$. Passing between the two event radii costs at most a further factor $\sqrt{k}$ per constrained coordinate. These factors change the log probability by at most $Ck\log(2k)$ relative to the log term in (3). This holds for product Haar independently of the ambient volume.

The event uses at most $4k$ raw links. At fixed exterior their joint conditional physical density has log oscillation at most $4k(12\beta+C_m)$: each varied link touches six Wilson faces, with individual price change at most $2\beta$, and the full massive log Pfaffian has [one-link oscillation at most $C_m$](positive_mass_ribbon_window.md). After Haar normalization this compares the conditional event probability to its product-Haar value on both sides; the event uses only those $4k$ links. Integration over the exterior proves (3). Thus (1)'s normalized exponent also holds along joint cutoff sequences, in the sense that $\log\Pr/[\tfrac12(3k-f)\log(\epsilon/\beta)]\to1$ whenever $(1+\beta+\log(2k))/|\log(\epsilon/\beta)|\to0$. In a prescribed positive vacuum of [the all-depth graph comparison](observed_physical_plaquette_masks.md), add $2zr+19440(1+z)^3$ on the right of (3), with $z$ the noise stiffness and $r$ its contracted spatial cycle rank.
