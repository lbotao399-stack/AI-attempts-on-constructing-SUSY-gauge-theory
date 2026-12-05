# Adaptive-center entropy of the true thermal law, and a signed-source restriction

Keep original admitted SU(2) fundamental links, full AP adjoint overlap and either the original positive massless vacuum law or the separately normalized complete terminal top law, along the running \(\beta=4\log N\). Volume is \(V=N^4\). The preceding rough Coulomb charts furnish a geometric condition under which an incoming inverse is controlled, but their spectral hypotheses do **not** follow merely from orbit covering. This note gives a sharp necessary count for such charts, valid even for data-dependent and randomized selection from a finite repertoire.

## Uniform Haar bound for an arbitrary center, allowing any site gauge

For a fixed center \(W\), define a fixed-radius invariant neighborhood by requiring the existence of site frames \(g_x\in SU(2)\) with
\[
 \sup_x\sum_{e=(y,z)}
 \bigl\|g_y U_e g_z^{-1}-W_e\bigr\|
             (1+d_N(x,e))^{-3}\le K
\]
for fixed \(K\) independent of cutoff. The center is any fundamental link field, not necessarily flat, of period three, or even admitted; all needed weights enter only on the input measure, not on the center. Summing over sites, the cubic kernel has row sum at least \(cN\), so for the same frames the full link chord sum is at most \(C_K N^3\).

Take an operator-norm \(1/N\)-net for a single SU(2) site, with at most \((C N)^3\) elements by the Haar volume of small chord balls, and replace each frame by a net point. Each link chord increases by at most \(2/N\), so the full \(4V\)-link sum remains \(O_K(N^3)\). For any specified site-net assignment, the transformed links are again independent Haar, since the frames are now fixed. Exponential tilting of the indicator of the chord-sum ball yields
\[
 \operatorname{Haar}\left\{\sum_e a_e\le C_KN^3\right\}
 \le e^{C_KV}\prod_{e=1}^{4V}
     \int_{SU(2)}e^{-N\|U-W_e\|}\,dU
 \le e^{-12V\log N+C_KV}.
\]
The uniform single-link upper \(C N^{-3}\) uses translated SU(2) radial Haar and elementary integration of the radial chord. Union over the site-frame net therefore gives the center-uniform bound \(e^{-9V\log N+C_KV}\) for the **orbit** Coulomb neighborhood. This treats arbitrary optimizing frames and is stronger than a single chosen global tree restriction.

With the common Wilson exponential removed, both original positive weights are at most one and their respective partition lower bounds are \(e^{-CV}(1+\beta)^{-(9V+3)/2}\), using the established original pressure estimate (for the terminal measure the lower may also use its constant-rank domination of bare vacuum). Thus for either actual normalized law \(\nu\),
\[
 \sup_W\nu(B_K(W))
 \le \exp[-9V\log(N/\sqrt{\beta})+C_KV]
 =:q_N .
\]
At this running scale \(q_N\to0\). In particular a family of \(e^{CV}\) coherent or rough prototypes cannot make such inverse-stability charts carry a fixed thermal fraction even if the frame and the choice among prototypes are optimized fieldwise.

## Matching leading entropy and exact adaptive information bound

For each fixed \(0<a<1\), any family of these neighborhoods whose union has mass at least \(a\) for either original law must have at least
\[
 \exp[9V\log(N/\sqrt{\beta})-C_{a,K}V]
\]
members. The scale is sharp for **geometry alone**. Indeed a sup-link orbit ball of radius \(c_K/N\) is contained in a Coulomb neighborhood of radius \(K\), since the upper cubic-kernel sum is \(C N\). The true thermal common-cover estimate in main **typical_patch_covering.md** gives at radius \(N^{-1}\) at most \(\exp[9V\log(N/\sqrt{\beta})+C_aV]\) ordinary sup-link orbit balls carrying mass at least \(a\) for both laws. Replacing their radius by any fixed smaller multiple costs at most another \(e^{C_KV}\) balls: after choosing orbit frames early, refine the \(4V\)-link product boxes by a constant-ratio group net, and project all refined centers back to orbit space. Thus the optimal log geometric cover has the same leading and first pressure-dependent coefficient for Coulomb neighborhoods as the quoted sup-link result. This does not make the centers' Green kernels under control.

There is also a formulation independent of the size of a chosen catalogue. Let \(U\sim\nu\) and let \(W\) be any adaptive, possibly randomized prototype with joint law \(\mathcal L(U,W)\), and put \(\pi=\Pr(U\in B_K(W))\). Under the product of the same two marginals the success probability is at most \(q_N\). Data processing for relative entropy through the success indicator gives
\[
 I(U;W)\ \ge\ \pi\log(1/q_N)-h_2(\pi)
 \ \ge\ \pi[9V\log(N/\sqrt{\beta})-C_KV]-\log2 .
\]
This remains true when working directly with gauge orbits, since membership depends only on orbits. For a finite label it lower-bounds its required Shannon information; continuous selectors may have infinite information, so this is not a prohibition on fully data-dependent centers. It rules out an adaptive finite-precision/reduced-information selection argument unless it actually supplies this amount of fine history data (and independently proves its spectral anchor). Adaptive frames alone do not help: they were already optimized in the orbit neighborhood. This is a quantitative obstruction specifically for using a global inverse-sup/Coulomb stability chart, not for local or purely spectral methods.

## The simplest charged B02 entry is genuinely positive, not a hidden sign cancellation

For the fixed-time physically compatible contact-subtracted chiral source family, the bare massless mixed reflected entry \(\langle\Theta F_0F_2\rangle_0\) lives in the true charge-one sector, where the four chiral modes are supplied by its positive-half chiral rows. It is the integral of the actual positive reduced Pfaffian times the kernel projection four-volume, multiplied by the exact positive physical source strength, and vanishes on the other topological/unsaturated fibers; see the original **chiral_terminal_zero_modes.md** and **reflected_chiral_powers.md**. Thus within this fixed word there is no cancellation between placements, signs of a gauge chart, or competing contributions of zero modes that can replace the missing pressure upper. Reflection relates its opposite entry by conjugation rather than subtracting it. The positive Gram condition instead requires the true quantitative bound \(|G_{02}|^2\le G_{22}\). Other noncompatible or linear-combination sources may have signed cancellations; this restriction only rules out appealing to them to estimate this specific literal matrix entry. No pressure or B02 gate is closed.