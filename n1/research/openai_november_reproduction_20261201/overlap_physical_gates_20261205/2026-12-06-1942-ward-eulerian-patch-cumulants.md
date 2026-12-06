# Ward: Eulerian patch graphs for actual normalized connected marks

Fix \(s\ge2\) finite variable-link patches \(S_i\) on a flat identity AP exterior, separated with no shared affected plaquettes and all isolated/subset/joint histories admitted. The number and cardinalities of patches and all original even source degrees are fixed. Distances \(d_{ij}\) include their bounded mark supports, \(d_*=\min_{i\ne j}d_{ij}\), and the physical mass is \(0\le m\le c/N\). All marks lie within their own patch, retaining literal contacts and, if specified, a local unfiltered link-kinetic insertion. There are no source paths crossing patches and no induced soft-filter insertions.

For a subset \(B\) form the normalized skew block Pfaffian from the two-patch note with \(G_{ij}=W_i(CD_{m,0})^{-1}W_j\) for \(i,j\in B\), and diagonal perturbations \(L_i\) including the literal fixed local auxiliary variables. Its square is \(\det(I+GL)\); normalization is the constant unit sign at \(L=0\). The native AP Fourier estimate gives \(\|G_{ii}\|_1+\|\partial_mG_{ii}\|_1\le C,\ \|G_{ij}\|_1\le C(1+d_{ij})^{-3}\). Let \(q_{ij}=C_0(1+d_{ij})^{-3}\) with sufficiently large fixed \(C_0\), and replace both directed blocks by \(t_{ij}G_{ij},t_{ij}G_{ji}\). The skew condition remains exact. Congruence changes sign on both copies of patch \(i\), with determinant \(+1\); it negates precisely the incident \(t_{ij}\). Hence every Taylor monomial in the \(t\)'s has even weighted degree \(\sum_{j\ne i}k_{ij}\) at every \(i\). Setting cross-block variables between disjoint groups to zero factors the normalized oriented Pfaffian into its exact factors, with no inverse of any \(D_U\). On \(|t_{ij}|\le q_{ij}^{-1}\) and the unit local source polydisc all normalized Pfaffians are uniformly bounded by the determinant trace-norm inequality, since the patch count is fixed.

The physical overlap subset is not additive. For Hermitian Wilson resolvents at \(it\), denote the actual joint reference by \(R_B\), isolated by \(R_i\), flat by \(R_0\), and the literal finite-link Wilson perturbations by \(\Delta_i\). Wilson-kernel additivity and the resolvent identity give exactly
\[
R_B-R_0-\sum_{i\in B}(R_i-R_0)
 =\sum_{i\ne j\in B}R_0\Delta_i R_i\Delta_j R_B .
\]
Each term has a native gapped resolvent across two separated supports; exponential endpoint estimates and integrable sign-resolvent norms give \(O(e^{-c d_*})\) in the flat-relative trace norm, using the uniform 4D free AP \(\ell^1\to\ell^2\) inverse. Local kinetic derivative corrections follow by the same resolvent difference on its two factors, preserving the original Wick order and contacts. A holomorphic auxiliary skew variable times the relative error, at radius \(e^{c'd_*}\), gives the exponential bound for raw Pfaffian coefficients by Cauchy before taking absolute values. This comparison uses no interpolation gap for the physical kernel and remains valid at exact Pfaffian zeros.

## Actual positive conditional normalization and connected marks

Normalize the independent original affected-collar Haar–Wilson law on each patch (normalization here is pure gauge only). The supports factor because affected plaquettes do not overlap; the unnormalized Pfaffian is still kept. Specify one bounded fixed-degree even exterior observable \(O_i\) per patch, taking its exact sign and known local coefficients. Represent the insertion \(1+z_i O_i\) by the linear operation on that patch's local Pf source polynomial: retain its constant coefficient plus \(z_i\) times the required even-word coefficient. This can include the single variable for a literal local skew kinetic insertion, and applies termwise to finite projections. It makes \(z_i\) source only the entire composite mark, not its separate bilinear pairs. Different patches' operations commute.

Integrate this additive modified normalized Pfaffian against the product gauge law, writing it \(F(\mathbf t,\mathbf z)\). It factors exactly across disconnected blocks of active cross variables and \(F(\mathbf0,\mathbf0)\) is the product of the true isolated positive physical Pf bodies relative to flat. The near-identity Haar ball and trace-norm Pf comparison give \(F(\mathbf0,\mathbf0)\ge C^{-1}(2+\beta)^{-C}\) at the actual coupling. There is no lower margin on pointwise Pfaffians. On the fixed rescaled unit polydisc \((q_{ij}t_{ij},z_i)\), \(F\) is uniformly bounded. Cauchy/Taylor from its constant term therefore ensures \(|F-F(\mathbf0,\mathbf0)|\le F(\mathbf0,\mathbf0)/2\) at radii \(|t_{ij}|q_{ij}\le \delta,\ |z_i|\le\delta\), where \(\delta=c_0(2+\beta)^{-C_1}\) with fixed constants. The analytic log branch then has magnitude \(O(\log(2+\beta))\). The actual normalized conditional connected cumulant is the coefficient of \(z_1\cdots z_s\) in the log of the full interacting integrated Pfaffian; its actual positive body is guaranteed by the joint near-identity lower bound. If all \(r_{ij}=q_{ij}/\delta\le1/2\) and the exponential absolute comparison error is sufficiently small relative to the body, the log of the actual partition differs from \(\log F(\mathbf1,\mathbf z)\) by \(C(2+\beta)^C e^{-c d_*}\) at smaller fixed multiples of the source radii. Consequently its connected cumulant obeys
\[
 |\kappa(O_1,\ldots,O_s)|\le C(2+\beta)^C
 \left[
 \sum_{\substack{\mathbf k:\ {\rm supp}\,\mathbf k\ \text{connected}\\
                  \sum_{j\ne i}k_{ij}\ {\rm even\ for\ all}\ i}}
           \prod_{i<j}r_{ij}^{k_{ij}}
       +e^{-c d_*}\right].
\]
Indeed, for a monomial with disconnected support set all absent cross variables to zero; the log factors into a sum over its connected pieces, so cannot contain every source \(z_i\). The incident sign congruence also passes to the local log. Cauchy gives the displayed bound. For three patches the graph sum is bounded by
\[
 C\,[r_{12}r_{23}r_{31}+r_{12}^2r_{23}^2+
 r_{12}^2r_{31}^2+r_{23}^2r_{31}^2] .
\]
If all three edge types occur, parity forces each multiplicity odd or each even; only two active types means they are both even. The remaining geometric sums are bounded. This quantity is a genuine connected cumulant under the actual conditional original Pf measure, not an auxiliary Gaussian or a ratio over separately tilted histories. In particular at fixed \(\beta\) and comparable large \(d\), three finite even marks have \(O(d^{-9})\) connected bound, versus \(O(d^{-6})\) at two patches. The \(\beta\)-polynomial losses and minimum separation condition are explicit limitations for a growing population of patches.

## Radical selection for the raw connected body

For an independent raw statement consider massless isolated nullities \(h_i\), with no margin. In the doubled normalized Pf formula at zero mass and with cross blocks zero, the isolated skew matrices have those same radical dimensions, by the exact skew Schur equations and invertibility of flat AP. Interpolate the diagonal \(G_{ii}\) and \(L_i\) massive changes using \(\lambda_i\), whose differences have localized trace/operator norm \(O(m)\). The cross massive blocks are the same as above. In a fixed isolated radical/complement basis an unperturbed entry cannot use a radical leg. A monomial with diagonal exponent \(a_i\) and cross exponents \(k_{ij}\) must obey
\[
 2a_i+\sum_{j\ne i}k_{ij}\ge h_i.
\]
For a raw coefficient with local source insertion the necessary inequality subtracts the number of its explicit supplied fine legs (count two per auxiliary skew update, also for a literal kinetic insertion). No further cancellation or equality is claimed. Cauchy bounds a vacuum monomial by \(C(C_2m)^{\sum a_i}\prod q_{ij}^{k_{ij}}\) on separate radii of order \(1/m\) and \(q_{ij}^{-1}\); the \(m=0\) assertion is by continuity. Subtract the set-partition Ursell sum of raw Pf bodies, each normalized by the same one-flat-body power appropriate to its connected component. Formally use \(\sum_{\pi}(-1)^{|\pi|-1}(|\pi|-1)!\prod_{B\in\pi}(p_{m,B}/p_{m,0})\). Disconnected graph coefficients cancel because each monomial factors over its components and the sum of partition Möbius coefficients over all coarsenings of a disconnected partition is zero. Thus the same radical and even-degree constraints apply with connected support. The actual nonadditivity error is \(O(e^{-c d_*})\) as above.

For three individually singular patches \(h_i\ge4\), put \(q=\max q_{ij}\). A connected even graph must have total cross multiplicity \(k\ge3\). Summing the three radical constraints gives \(\sum a_i\ge\max(0,6-k)\); for \(k=3,4,5,6+\) the geometric series consequently yield
\[
 C[m^3q^3+m^2q^4+m q^5+q^6+e^{-c d_*}]
\]
for the absolute raw normalized connected vacuum numerator. Same-law product sector integration over isolated indices \(|\operatorname{ind}D_i|\ge j_i\) keeps \(S_W=\sum S_i\ge c\sum j_i\), and division by the positive joint physical Pf body costs at most \(C(2+\beta)^C e^{-c\beta\sum j_i}\) times this bracket in the resulting sector bound. This last cluster quantity is a raw connected numerator divided once by the true joint body, not the log of a sector-projected vacuum; a sector body may vanish. No ambient Ward sign, rough-exterior comparison, full B02, or score credit follows.
