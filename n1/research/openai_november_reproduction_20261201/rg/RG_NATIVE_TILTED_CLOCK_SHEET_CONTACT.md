# Constant-spacing native AP contact stability on tilted clock sheets

Fix an integer vector \(a\in\mathbb Z^3\) and a finite set of clock offsets \(B\subset\mathbb Z\), independently of \(N\). Consider arbitrary noncommuting actual Wilson link clusters of bounded diameter whose endpoints lie in the thickened tilted sheet
\[
 \{(t,x):t=a\cdot x+b\pmod N,\ b\in B\}.
\]
Cluster spatial representatives are \(R\)-separated in periodic spatial distance, with \(R\) a sufficiently large constant depending on \(a,B\) and the fixed diameter. Take \(m=\mu/N,\ |\mu|\le1\) as before and retain the same distinct on-site mass probes at equal spatial site, macroscopically separated clocks, and macroscopic buffers from the changed links. Then the native AP Majorana inverse exists and
\[
 |H_U-H_0|\le C JN^{-9},\qquad -H_U\ge\tfrac12 c_\delta N^{-6}.
\]
Here \(H\) is the **same original separated bare-mass cross contact** and \(J\) the number of defects. Order \(N^3\) clusters are allowed. For \(a=(1,0,0)\), these can occupy order \(N\) distinct physical clocks; treating each clock as a separate ordinary collar would instead require growing spatial separation. This is a deterministic support extension, not an interacting cutoff distribution or critical-mass argument.

## AP restriction to a tilted sheet

Write \(G_0=D_0^{-1}\) with the original free Wilson symbol
\[
 D_0(p,k)=m+(1-\cos p)+\sum_j(1-\cos k_j)+i\gamma_0\sin p+i\sum_j\gamma_j\sin k_j.
\]
The variables are AP \(p=(2l+1)\pi/N\) and periodic spatial \(k_j=2\pi l_j/N\). Lift sheet endpoints to \(t=a\cdot x+b\) in the integer covering. Replacing a physical clock by this lift multiplies a kernel row or column by the AP seam sign; those factors conjugate the restricted operator unitarily. Tangential functions are quasi-periodic: stepping one spatial coordinate by \(N\) changes the lift by \(a_jN\), so the corresponding factor is \((-1)^{a_j}\). In the tangential Fourier frame the grid is therefore \(q=k+ap\bmod 2\pi\), independent of the chosen \(p\) as a set. The restricted inverse multiplier from sheet \(b'\) to sheet \(b\) is exactly
\[
 M_{b-b'}(q)=\frac1N\sum_{p\ {\rm AP}} e^{ip(b-b')}D_0(p,q-ap)^{-1}.
\]
We prove a uniform bound, retaining both physical temporal directions and the seam.

Away from \((p,k)=(0,0)\) on the Brillouin torus the inverse has uniformly bounded norm, by continuity, compactness, \(|m|\le1/N\) and the Wilson absence of doublers. For \(q\) outside a sufficiently small fixed neighborhood of zero (depending on \(a\)), \((p,q-ap)\) stays away from that point. For \(q\) in this neighborhood use centered representatives, a small fixed \(\varepsilon>0\), \(c=1+|a|^2\), and \(p_*=(a\cdot q)/c\). When \(|p-p_*|\le\varepsilon\), both coordinates \(v=(p,q-ap)\) lie in a Taylor chart; the complementary modes stay away from zero. Within the chart one has, uniformly,
\[
 D_0(v)^{-1}=\frac{m-i\gamma\cdot v}{m^2+|v|^2}+O(1).
\]
Indeed the exact scalar squared denominator is \(m^2+|v|^2+O(|m||v|^2+|v|^4)\), uniformly comparable to \(m^2+|v|^2\); the inverse numerator differs by \(O(|v|^2)\). Multiplying the denominator difference by the linear numerator and dividing by both denominators bounds its contribution by \(C\). The factor \(e^{ip(b-b')}\) can be replaced in this singular part by \(e^{ip_*(b-b')}\): the difference is at most \(|b-b'||p-p_*|\), which times the singular kernel is bounded by \(C_B\), because \(|v|\ge\sqrt c\,|p-p_*|\).

Set \(v_*=(p_*,q-ap_*)\). Then \(v_*\perp (1,-a)\) and \(|v_*|^2=|q|^2-(a\cdot q)^2/c\ge |q|^2/c\). The constant numerator \(m-i\gamma\cdot v_*\) is controlled by the normalized absolute sum of \(s/((p-p_*)^2+s^2)\), where \(s^2=(m^2+|v_*|^2)/c\). If \(q\ne0\), its shifted AP tangent grid gives \(|q|\ge\pi/N\). Thus \(s\ge c_a/N\); counting one-dimensional dyadic shells at scales \(s,2s,\ldots\) gives a uniform bound. The remaining singular numerator is proportional to \(p-p_*\). To bound its signed normalized sum, put \(\Delta=2\pi/N\); the positive magnitudes and negative magnitudes on the shifted grid are \((j+\theta)\Delta\), \((j+1-\theta)\Delta\) for \(0\le\theta<1\), allowing zero as a zero summand. Pair them within the symmetric cutoff \(|p-p_*|\le\varepsilon\), leaving at most one unpaired endpoint of size \(O(1)\). The first pair contributes \(O(1)\) after normalization by \(N\), since \(|u/(u^2+s^2)|\le (2s)^{-1}\). For \(j\ge1\) the mean value theorem and \(|(u/(u^2+s^2))'|\le (u^2+s^2)^{-1}\) give pair differences at most \(1/(j^2\Delta)\); \(N^{-1}\) and \(\sum_{j\ge1}j^{-2}<\infty\) complete the estimate. If \(q=0\), then \(p_*=0\) and the odd part cancels by exact AP pairing. The mass term at \(q=0\) obeys \(N^{-1}\sum |m|/(p^2+m^2)\le C\) using the AP gap and \(|m|\le1/N\), also if \(m=0\). This proves \(\sup_q\|M_d(q)\|\le C_{a,B}\) and a uniform restricted operator norm over all the fixed offsets.

## Actual defect interface and probe contact

Use the original bounded-rank endpoint representation \(D_U=D_0+EVE^*\), and established uniform single-cluster inverse for genuine arbitrary-strength noncommuting finite-diameter changes. Smooth each marked endpoint in the **same sheet layer** by averaging over a tangential spatial cube of radius \(\lfloor R/C_a\rfloor\). Its time coordinate follows the sheet with the original AP seam transport. Distinct cluster supports on any one lifted layer are spatially disjoint; within a cluster the overlaps have fixed multiplicity. Thus the smoothed embedding \(F\) has norm \(O(R^{-3/2})\) and \(\|F^*G_0F\|\le CR^{-3}\). Removing cluster-diagonal blocks multiplies this bound by at most two.

The difference from the original interface, for different clusters, is bounded by \(C_a R(1+d_{ij})^{-4}\). Indeed one unit tangent displacement is a fixed number of coordinate unit moves because \(a\) is fixed; use first-difference \(O((1+d)^{-4})\) also in the time direction. This is the same free dyadic Fourier estimate as for a spatial difference, now with multiplier \(e^{ip}-1\) on the AP grid. It includes the seam by working on integer lifts. Make the smoothing radius fraction small enough that distances remain comparable using the spatial separation. Three-dimensional spatial packing bounds both discrepancy row and column sums by \(CR^{-3}\), since there are at most \(C2^{3h}\) centers in a ball of radius \(2^{h+1}R\), and \(R\sum_h 2^{3h}(2^hR)^{-4}=O(R^{-3})\). The approximate embedding thus bounds the genuine off-diagonal interface by \(O(R^{-3})\).

Absorb the off-diagonal interface into the direct sum of the original invertible single-cluster blocks by a Neumann bound, uniformly at large fixed \(R\). Each external free vector from the original probes is \(O(\sqrt J N^{-3})\) by the actual buffers. Woodbury changes the cross propagator by \(O(JN^{-6})\). In the original native Pfaffian Hessian \(H_U=\tfrac12\operatorname{tr}[G_U(x,y)G_U(y,x)]\), this gives error \(O(JN^{-9}+J^2N^{-12})=O(JN^{-9})\), with \(J\le C(N/R)^3\). The established flat margin \(-H_0\ge c_\delta N^{-6}\) then gives the theorem by increasing \(R\). All links enter exactly as the original arbitrary-strength native adjoint transport; no surrogate Wilson measure or source decay rate is substituted.

The exact modular companion replays 9,436,908 comparisons including 405 reconstructed native Wilson position-space fixtures, several positive and negative integer shears, AP seam crossings and all five scalar/gamma numerators. It verifies the discrete Fourier rearrangement, not the analytic uniform bound.
