# All-axis Wilson gauge force without a Haar-divergence term in the physical limit

Take the fine strict-pole Wilson sea, its compatible source tilings, and its [complete canonical norm](critical_mass_canonical_pinned_radius.md) at any fixed $h>\sqrt{2G_4(0)}$. Let the fine Wilson stiffness be $\beta=4\log N/K$, with fixed $K>0$. Through the first $j$ actual side-three gauge blocks suppose their stiffnesses lie between $c\beta$ and $c^{-1}\beta$ for fixed $c>0$. For a unit generator on one retained edge of any orientation there is a smooth lift through all $j$ layers with
$$
 \left|
  Z^{-1}\int (Y_0w)\Phi K\,dH+
             \left\langle\sum_{i=0}^jY_i\Phi\right\rangle
 \right|\le C^j\beta^{-1}\|\Phi\|_h,\qquad j\ge1 .
 \tag{1}
$$
Here $w$ is the original microscopic Wilson–Majorana weight and $Y_j$ is the unit terminal derivative. The norm is the supremum of the fine canonical coefficient sum over all gauge histories, including the outgoing links, after any intermediate Majorana variables are integrated by their exact kernels. The derivatives on its left act before this operation, which they commute with because the lift fixes the fermion averages. For terminal gauge coefficients alone the contact is just $Y_j\Phi$. The bound tends to zero even along growing $j$ with $C^j/\beta\to0$. The [finite-cutoff exact all-axis equation](critical_mass_physical_eom_all_axes.md) uses a different lift and retains its Haar divergences.

**Smooth crossing field.** Use the private crossing $B_r$ and the quaternion map $A_r$ of the exact equation. Let $\delta$ be the largest elementary face chord in the two-cell patch of this transition. For one offset the three prefix transports to the same crossing tail differ by at most $C\delta$, and the same holds for the three suffix transports from its head. Indeed the differences are fixed contractible loops in the source and target cells; filling with the bounded number of elementary faces bounds a fundamental chord by their sum. Thus the three orthogonal quaternion maps $O_l$ whose mean is $A_r$ differ in operator norm by at most $C\delta$. Exactly
$$
 I-A_r^* A_r=\tfrac13\sum_{l\;\mathrm{axial\ offsets}}
                 (O_l-A_r)^*(O_l-A_r).
 \tag{2}
$$
Also the 27 means $A_rB_r$ differ from the common straight root transport by at most $C\delta$, by the same fixed fillings of the root–line–root paths. The constants are uniform in the color frames.

For a left generator $X$ at the outgoing link, write $X$ also for its real skew left multiplication on quaternions. Choose a smooth scalar function $\chi(A_r)$ equal to one in a fixed neighborhood of $A_r^*A_r=I$ and zero when its smallest singular value is at most $1/2$ (a smooth cutoff in the determinant of $A_r^*A_r$ suffices since $\|A_r\|\le1$). Put
$$
 G_r=\chi(A_r)A_r^{-1}XA_r,\qquad
 \alpha_r=\langle B_r,G_rB_r\rangle,\qquad
 YB_r=G_rB_r-\alpha_r B_r ,
 \tag{3}
$$
extending $G_r$ by zero on its excluded neighborhood. Each field has norm at most $C|X|$ globally. Its divergence on the unit three-sphere is $\operatorname{tr}G_r-4\alpha_r=-4\alpha_r$, since $G_r$ is independent of $B_r$. When $\delta$ is below a fixed small constant all cutoffs equal one. By (2), writing $A_r=U_r(A_r^*A_r)^{1/2}$ with $U_r$ orthogonal, $G_r$ differs by at most $C|X|\delta^2$ from the skew map $U_r^*XU_r$. Thus $|\alpha_r|\le C|X|\delta^2$.

On this good patch $E=XM-YM=27^{-1}\sum_{r\;\mathrm{transverse\ offsets}}\alpha_r A_r B_r$. Its norm is at most $C|X|\delta^2$ and its component perpendicular to $M$ is at most $C|X|\delta^3$ since $|M|\ge1/2$ and each $A_rB_r$ is within $C\delta$ of the same unit transport. For the actual kernel of stiffness $t$,
$$
       (X_V+Y)\log k(V;M)=-t\langle V-\bar V(M),E\rangle .
 \tag{4}
$$
The conditional mean $\bar V(M)$ is parallel to $M$. On the good patch the first absolute centered moments of $V$ in the parallel and transverse directions are bounded by $C/t$ and $C/\sqrt{t}$ respectively by the [normalized quaternion calculation](critical_mass_physical_eom_contact_lift.md). This gives an absolute cost $C(\delta^2+\sqrt t\,\delta^3)$ times any deterministic bound for $|X|$. The conclusion still holds if $X$ depends on $V$ or later variables: the bounds on both components of $E$ were uniform in its direction and are applied before integrating $V$. On the complementary patch the score and divergence cost at most $C(t+1)|X|$.

**Curvature through the actual kernels.** Use as positive fine majorant the maximum of all normalized absolute canonical cofactors, and multiply it by the normalized genuine gauge kernels at every step. Its total mass relative to $Z$ tends to one. Under its probability normalization the fine single-face chord has $p$-th norm at most $C_p\beta^{-1/2}$ for $p=2,3,4$: the original absolute vacuum has these moments by the [strict-pole comparison](critical_mass_subpole_curvature_clusters.md), and the integrated positive excess over this vacuum decays faster than every inverse power of $N$. All chord variables are bounded.

At each step let $T$ be the straight three-bond transport. Conditional on the incoming gauge field,
$$
 \big(\mathbb E[|V-T|^p\mid U]\big)^{1/p}
           \le C_p t^{-1/2}+C\delta .
 \tag{5}
$$
On the good patch use $|T-M/|M||\le C\delta$ and the actual one-link concentration. On its complement the chord bound by two is absorbed by $C\delta$. A retained plaquette differs in chord from the straight fine side-three square by at most the four edge errors in (5), after which an exact filling by nine original faces bounds the latter chord. Each $\delta$ is at most the sum of a bounded number of incoming face chords. If $d_{i,p}$ is the maximal single-plaquette $p$-th norm at level $i$, Minkowski gives $d_{i,p}\le C d_{i-1,p}+C_p t_i^{-1/2}$. For the three required values of $p$ this yields $d_{i,p}\le C^{i+1}\beta^{-1/2}$. The same bound, with a fixed extra factor, applies to all the local $\delta$ norms at level $i$.

For bounded joint tests the integrated cost of one score and its crossing divergences, divided by the deterministic bound on $|X|$, is at most
$$
 C\big(d_{i,2}^2+\sqrt{t_{i+1}}d_{i,3}^3+
                     (1+t_{i+1})d_{i,4}^4\big)
          \le C^{i+1}/\beta .
$$
The last term uses Markov's inequality on the bad patch. Propagate (3) downwards. Each parent has 27 child directions at most $C$ times its norm. For the divergence on the differentiated layer all its ancestor coefficients are fixed. Sum these bounds over the descendants and levels, enlarging $C$ once. All $Q_i$ and the fermion kernels are unchanged. Integration by parts in the exact joint law gives (1), including all original hopping variations, coincident contacts, and signed Pfaffian zeros. Reaching a terminal resolution of fixed physical size takes $j$ of order $\log N$ and lies beyond this error bound.
