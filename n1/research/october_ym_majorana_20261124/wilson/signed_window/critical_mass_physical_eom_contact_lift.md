# Fine Wilson equations of motion tested on the actual blocked gauge and Majorana sources

Use the original signed compact Wilson–Majorana weight, the [normalized 81-path gauge kernel](../../../stage40_20261124/compact/averaged_compact_coercivity.md), and the [physical side-three Majorana block](../../../stage30_20261124/wilson/exact_blocking.md). The fine gauge and fermion equations here differentiate the original measure before integrating any Pfaffian. For the estimates take $\beta=4\log N/K$, fixed $K>0$, $-b/\beta\le m\le0$ at any fixed $b<b_{\rm pole}$ on the compatible [strict-pole source tilings](critical_mass_canonical_all_running.md). The outgoing gauge links are integrated against their actual kernels.

**An actual coarse gauge derivative from one fine bond.** At one prescribed coarse edge let $V\in SU(2)$ be its outgoing link and $M$ the average of its 81 fine transports, both regarded as quaternions with the original real pairing $\langle V,M\rangle=\operatorname{Re}\operatorname{tr}_{\bf2}(V^{-1}M)/2$ for unit $V$. Denote its normalized conditional gauge density by $k(V;M)=\exp(\beta\langle V,M\rangle)/\int\exp(\beta\langle V',M\rangle)dV'$. Let $X$ be an imaginary quaternion of norm at most one generating the left variation $X_VV=XV$. All statements may be contracted covariantly at the root.

Let $T$ be the original straight three-link root-to-root transport on this edge. Among the 81 paths the three offsets with every transverse coordinate zero each give exactly $T$: their root and target prefixes telescope along the same line. Only these three paths traverse the central crossing fine bond on that line, and no path of another coarse edge traverses it. All root forests lie inside individual cells. Vary this single fine bond by the vector field $Y$ defined by

$$
 YT=27[XM-\xi T],\qquad \xi=\langle XM,T\rangle .                   \tag{1}
$$

The bracket is tangent at $T$. Left multiplication by the inverse of the fixed preceding two transports gives the tangent at the actual fine link. In particular $Y$ is globally smooth, $\|Y\|\le27$, and its divergence for the one-bond Haar measure is bounded by an absolute constant since $M=T/27$ plus a constant in this variable. All the gluino transport averages and all other gauge-block factors are unchanged. One has $YM=XM-\xi T$ exactly. Writing $\overline V(M)=\int V k(V;M)dV$, differentiation gives

$$
 X_V\log k+Y\log k=-\mathcal R,\qquad
 \mathcal R=\beta\xi\,\langle V-\overline V(M),T\rangle .             \tag{2}
$$

Indeed $\overline V(M)$ is parallel to $M$ by rotational invariance, also at $M=0$ by symmetry; the log Haar normalization contributes exactly the displayed centering. The estimate uses no inverse of a derivative of $M$.

Let $w$ be the full original fine Wilson gauge/Berezin density in the fixed reference measures and let $\Phi$ be a differentiable gauge test with an arbitrary ordered polynomial in original fields. The combined fine and outgoing Haar integration by parts gives the exact Ward identity

$$
 \big\langle (X_V+Y)\Phi\big\rangle+
 Z^{-1}\!\int \Phi\,[Yw+(\operatorname{div}Y)w]k\,dH
                       =\langle\mathcal R\Phi\rangle .                \tag{3}
$$

The second integral includes all other unchanged kernels and the original Berezin integrations in their order; the gauge generators are even. Thus $Yw$ contains both the local gauge-action variation and the true two-gluino hopping variation at the marked fine bond. An equivalent formula retains further downstream observables by first integrating them to a test of the immediate blocked variables. A gauge test independent of $V$ has exactly zero radial right side when its other factors are independent of this outgoing link.

**A vanishing remainder in the full canonical source norm.** Let the absolute canonical coefficient sum of $\Phi$ at radius two, uniformly in its gauge coordinates, be at most one. For coefficients depending on this outgoing $V$ define the Lipschitz bound using the same absolute coefficient-sum norm. In the original unconditioned normalized signed integral,

$$
  |\langle\mathcal R\Phi\rangle|\le C_b\beta^{-1/2},\qquad
  |\langle\mathcal R\Phi\rangle|\le C_b\beta^{-1}
                 \operatorname{Lip}_V(\Phi).                         \tag{4}
$$

Here the other first-step outgoing gauge links may enter the test arbitrarily. The estimates apply to the fine canonical polynomial after any outgoing Majorana variables have been integrated by their exact contact kernel, using its actual coefficient norm. A test with arbitrary fixed finite source radii is covered with its own stated norm. In the left side of (3) smooth coefficients suffice for both derivatives. The first estimate on its right holds for bounded measurable coefficients as well.

For proof, set $\delta=\max_i|T_i-T|$ over the 81 paths, so $|M-T|\le\delta$ and $|\xi|\le\delta$. All path differences are bounded by sums of a fixed number of plaquette chords by fillings in the fixed two-cell patch. Under the original normalized absolute vacuum at a strict margin, $\mathbb E\delta^p\le C_{p,b}\beta^{-p/2}$ for every fixed $p$, by the [one-face exponential and all-real-seam comparison](critical_mass_subpole_curvature_clusters.md). The same moment bound holds when the vacuum is replaced by the positive fieldwise maximum of the absolute $2k$-coordinate cofactors divided by $2^{2k}$ over all degrees. Indeed this maximum dominates $|P_m|$ pointwise and its integrated excess over $|P_m|$, divided by the signed vacuum, is $O(e^{-c\beta})$ by the all-running proof. The boundedness of all the bare chord variables absorbs that difference at every fixed moment. This is a single common majorant for tests whose coefficients depend on $V$ or on the histories.

On $\delta<1/2$, put $t=\beta|M|$ and $H=M/|M|$. Under the actual conditional density of $V$, the $L^p$ norms of its components tangent to $H$ are at most $C_p t^{-1/2}$, and that of its centered parallel component at most $C_p t^{-1}$. In quaternion polar angle $\omega$ about $H$ the Haar radial element is proportional to $\sin^2\omega\,d\omega$, and the weight is $e^{-t(1-\cos\omega)}$. Its integral is bounded below by $c t^{-3/2}$ on $0\le\omega\le t^{-1/2}$. The global inequalities $1-\cos\omega\ge 2\omega^2/\pi^2$, $|\sin\omega|\le\omega$, and $1-\cos\omega\le\omega^2/2$ give the stated moments after radial integration. Since $T$ has tangential component at most $C\delta$ relative to $H$, it follows that $\|\mathcal R\|_{L^p(V|M)}\le C_p(\delta+\sqrt\beta\,\delta^2)$. This gives the first bound. For the second, subtract the test at $V=H$ using exact centering, then conditionally apply Cauchy–Schwarz with $\|V-H\|_{L^2(V|M)}\le C\beta^{-1/2}$. On $\delta\ge1/2$ the crude bound $|\mathcal R|\le C\beta$ and an arbitrarily high fixed moment of $\delta$ suffice in both cases, using any fixed subtraction point for the Lipschitz estimate when $M=0$. All Gaussian estimates here are for the actual one-link conditional kernel, not for a substitution in the gauge integral.

**Exact all-depth fermion equation and all composite contacts.** At each fixed compact gauge history write $Q_i$ for the $i$th real covariant coisometry and $\lambda_i$ for the fermion after $i$ blocks. Its original kernel depends on $\lambda_i-Q_i\lambda_{i-1}/\sqrt3$. Given a direction $e$ in the terminal fermion fiber after $j$ blocks, set $w_j=e$ and $w_{i-1}=\sqrt3 Q_i^* w_i$. Then $Q_iw_{i-1}/\sqrt3=w_i$ at each step and $\|w_i\|=3^{(j-i)/2}\|e\|$. Let $\partial_{w_i}$ denote the left Grassmann derivative of the corresponding field. The sum of these derivatives annihilates **each** kernel. With the original skew matrix $A_m=CD_m$ and any test polynomial $\Phi$ at any combination of depths, integration of the combined Berezin derivative gives

$$
  \big\langle (w_0^TA_m\lambda_0)\,\Phi\big\rangle
                    =\left\langle\sum_{i=0}^{j}\partial_{w_i}\Phi\right\rangle .      \tag{5}
$$

For the density at fixed terminal fermion the unmatched derivative is $\partial_e$ of its undivided density: the source-density derivative equals the integral of the right integrand minus the left integrand. The identity is fieldwise before gauge averaging and retains all zero-mode saturation. On a word of odd rows the contact with its $l$th letter has sign $(-1)^{l-1}$ and replaces that letter by its pairing with the corresponding $w_i$; equal-site, equal-time and coincident composite letters obey this same left derivative. The earlier gauge transports may depend on the entire gauge history. No contact from their differentiation occurs in (5) because the derivative is fermionic.

For a terminal unit direction and a physically normalized fine row $f$ of norm $O(3^{-j/2})$ one has $|fw_0|\le 3^{j/2}\|f\|=O(1)$. Terminal unit rows have contact at most one. At fixed terminal side, throughout the strict margin, the [complete signed contact/source estimate](critical_mass_canonical_all_running.md) therefore bounds (5) on arbitrary fixed products of physically normalized fine and terminal rows by the sum of these contact factors times the uniform bounds on the remaining words, including bounded gauge spectators. The factor of $3^{j/2}$ is essential for the original microscopic equation at fixed physical resolution. Equation (5) is exact for every finite $j$ without any small-curvature assumption; (4) concerns one actual gauge blocking step. Full E10 also requires a common interacting continuum hierarchy and the gauge equation through its physical cutoff limit.
