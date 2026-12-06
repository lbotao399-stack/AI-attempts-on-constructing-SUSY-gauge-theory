# Native conditional nodal crossing in the true proposal-mass coordinate

Use the original literal \(J=n_m/T_m\), actual positive microscopic AP overlap, unchanged terminal and Wilson/collar. Let the proposal base \(\pi\) be the actual positive top \(\nu\) with \(Y=J\), or the actual geometric marked law \(\rho=P_\times\nu/\nu P_\times\) with \(Y=J/P_\times\). In both cases \(H=\pi|Y|>0\), and endpoint Metropolis correction by \(|Y|\) gives exactly the original absolute law \(W_\beta|n_m|\). For the geometric choice work on the nonzero row support; in the off-source primitive a zero row forces \(J=0\). The bounds below are on true accepted crossings, not the sign of their imbalance.

## Actual one-/two-slot projected law and the exact local node coefficient

Disintegrate the genuine \(\pi\) over the immutable exterior and, if relevant, native \(U(1)\) coset variables (or the transverse coordinate of a two-slot chart). Denote by \(e\) all fixed coordinates, and take an interval \(I_e\) of a real native chord inside strict admitted support, with genuinely positive continuous conditional density \(p_e(\theta)\,d\theta\). It is the density relative to the **full** true conditional probability, not renormalized on \(I_e\). The actual proposal-mass coordinate
\[
 r=r_e(\theta)=\int_{I_e\cap(-\infty,\theta]}p_e(u)\,du
\]
oscillates over \(0<r<M_e=\pi^e(I_e)\). The original conditional law there is exactly \(dr\). Keep outside \(I_e\) fixed. With equal probability propose \(r\mapsto r\pm s\) if the destination lies in this interval, otherwise stay put. The nontrivial transitions are symmetric with respect to \(dr\), so this is an exactly reversible proposal for the **full actual** conditional base. In particular there is no artificial wrap across two signs at the interval endpoints. The final accept uses actual \(|Y|\); its unnormalized two-way conditional flux is
\[
 \mathcal W_e(s)=\int_0^{M_e-s}
    \min\big(|Y_e(r)|,|Y_e(r+s)|\big)\mathbf1_{Y_e(r)Y_e(r+s)<0}\,dr ,
\]
zero when \(s\ge M_e\). The actual normalized ambient accepted flux is \(\int\mathcal W_e(s)\,\pi^{\rm ext}(de)/H\). The two oriented stationary fluxes are equal, no matter their differing sign-conditioned transition rates.

At an interior odd node of order \(k\), \(Y_e(r_0+h)=c_e h^k+o(|h|^k)\), \(c_e\ne0\), its localized contribution is exactly, to leading order,
\[
 \mathcal W_{e,r_0}(s)
   =\frac{|c_e|}{2^k(k+1)}\,s^{k+1}+o(s^{k+1}).
\]
Indeed the crossing lies in \(r_0-s<r<r_0\), and after scaling to \(u\in(0,1)\) the coefficient is \(\int_0^1\min(u^k,(1-u)^k)\,du=1/[2^k(k+1)]\). If instead the factor bound \(|Y_e(r_0+h)|\ge c|h|^k\) and opposite signs are verified on both sides for \(|h|\le r_*\), the same formula with \(\ge\), coefficient \(c\), and no remainder holds for \(0<s\le r_*\). The true coefficient in native coordinates is
\[
 |c_e|=\frac{|\partial_\theta^kY_e(\theta_0)|}{k!\,p_e(\theta_0)^k}.
\]
For \(\pi=\nu\) the derivative numerator at a root of this order is \(|\partial_\theta^k n_m|/T_m\); for \(\pi=\rho\) it is \(|\partial_\theta^k n_m|/(T_mP_\times)\). Lower derivatives vanish, so no derivative of the positive denominator survives at that order. For a simple root this is the exact true first-order nodal coefficient, not a derivative of the Wilson potential or of a frozen propagator. Even-order nodes need not cross.

For finitely many separated roots on a compact interior interval, the local contributions add for small enough \(s\). Fatou yields an actual ambient \(\liminf\) lower in any positive exterior family with those nodes, with the coefficient integrated under the genuine \(\pi^{\rm ext}\). This is not a claim of uniformly simple roots or of uniform coefficient size. In particular the actual same-exterior strict opposite-sign temporal pair from the verified native jump construction provides open exteriors with an interior sign change on a strictly admitted real chord between the two signs. Analyticity of the original \(n_m\) there (true gapped donor, actual terminal and source) implies at least one finite odd-order zero for every such exterior. This gives a strict polynomial small-step lower at each audited cutoff: some odd finite \(k_N\) occurs on an exterior subset of positive true proposal mass with positive integrated local limit. One can phrase this without selecting roots measurably: the finite-count conditions give \(\bigcup_{k\ {\rm odd}}\{\liminf_{s\downarrow0}\mathcal W_e(s)/s^{k+1}>0\}\) covering that open family. The flux is continuous in \(s\) by its cutoff-continuous \(\min\) integrand across literal sign nodes, so these are measurable (use rationals). Choose one positive-measure term and apply Fatou again. This is a fixed-cutoff lower; this argument supplies neither a cutoff-uniform \(k_N\), actual exterior mass, nor a cofinal nonzero first-order slope.

## Finite quantitative lower without resolving every literal node

There is also a native jitter construction when an actual conditional sublevel bound is available but derivative orders or separations are unknown. On \(0\le r\le M_e\), let the reversible proposal density off the diagonal be
\[
 (2\ell)^{-1}\mathbf1_{|r-r'|\le\ell}\,dr',
\]
adding the missing boundary probability on the diagonal and fixing the outside of \(I_e\). This is an exact symmetric kernel in the genuine mass coordinate. Assume each actual sign set within \(I_e\) has proposal mass \(\ge\ell>0\) and the exact-zero set has zero \(\pi^e\) mass there, as happens on a nonidentically-zero actual analytic interval. Its raw proposed crossing mass within \(I_e\) is at least \(c_0\ell\) with universal \(c_0=1/144\) sufficient (counting both oriented pairs), independently of the sign geometry. For proof partition the interval into equal bins of length \(h\in[\ell/3,\ell/2]\). If some bin contains at least \(h/4\) of each sign, within-bin cross pairs have pair mass \(\ge h^2/16\). Otherwise each bin has a strict majority sign of mass \(>3h/4\). If two neighboring bins have opposite majority, their cross pairs of mass \(\ge9h^2/16\) are within the allowable distance. If every bin shares the same majority, the sum of within-bin cross pair masses is at least \(3h/4\) times total minority mass, which is at least \(\ell\). Divide the pair bounds by \(2\ell\); all factors use the actual raw conditional proposal mass in \(I_e\).

Now let \(q_e(u)=\pi^e(0<|Y|\le u,\ I_e)\). Removing crossings where either endpoint is in this low-amplitude set costs at most \(2q_e(u)\) of raw crossing probability, by exact proposal stationarity in the same exterior; after this removal \(\min(|Y_x|,|Y_y|)\ge u\). Consequently the true local unnormalized accepted flux obeys
\[
 \mathcal W^{\rm jitter}_e(\ell)\ \ge\
 u\,[c_0\ell-2q_e(u)]_+.
\]
For example an actual bound \(q_e(u)\le C_e u^\alpha\) yields a local lower of order \(\ell^{1+1/\alpha} C_e^{-1/\alpha}\) with explicit universal factors by taking \(u=(c_0\ell/(4C_e))^{1/\alpha}\), inside its proven range. This lower remains valid for fragmented or clustered roots and can be integrated over exactly the verified exterior population. It needs a true conditional sublevel and two-sign mass bound; it does not assume those on typical rough histories. In geometric units this uses the unaltered \(\rho\) and ratio \(Y=J/P_\times\), not the arithmetic one-flat-source supplier. The criterion, the finite-cutoff lower, and the exact local exponent do not determine the sign of the original unrestricted integral and earn no score.
