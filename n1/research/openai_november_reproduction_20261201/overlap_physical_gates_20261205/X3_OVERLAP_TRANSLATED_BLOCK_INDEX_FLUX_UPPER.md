# An actual \(O(\beta^{-1})\) flux ceiling for uniformly translated finite index blocks

The law is the original normalized absolute literal-source law \(\nu(dU)=W(U)|n_m(U)|d{\rm Haar}/Z_{\rm abs}\), with the genuine positive mass, AP seam, terminal, and collar. The known actual thermal pressure gives \(E_\nu E_W\le CV/\beta\), \(V=N^4\), with no translation invariance of the marked law assumed. Choose a uniformly random translation of the fixed finite block of links and propose native whole-block product Haar replacement, with its exact original-abs-law Metropolis acceptance. Symmetric restrictions (including cold throttles, if any) only reduce the directed flow. The stationary current which changes actual Wilson-donor index obeys
\[
  F_{\mathrm{index\ change}}\le C_{\mathrm{block}}/\beta .
\]
It is a bound on the normalized original flow, not a phase ratio or deficiency of positive-mass Pfaffians.

## Fixed-box index-change barrier without a gauge approximation

Let \(P\) be the allowed replacement links at one label, and take a finite cubical padded box \(B\) containing both endpoints of those links well inside its connected outer shell, with every affected face inside \(B\). Suppose two fields agree outside \(P\). For the original plaquette deficit \(D_p=1-\operatorname{ReTr}U_p/2\) write \(E_B=\sum_{p\subset B}D_p\). There is a strictly positive constant \(\epsilon_B\), independent of \(N,\beta,m\), such that if both original endpoint energies \(E_B\) are less than \(\epsilon_B\), their overlap indices agree.

To prove this, fix a tree of \(B\) rooted on the shell, which first spans the connected shell graph and then spans the interior. Gauge-fix each field on that tree with the same root frame. Since their shell links agree, both gauge maps agree at every shell site, and extend identically outside \(B\) (the periodic site gauge preserves the original AP spin boundary). In this gauge the fields agree off the internal portion; every possibly different face stays in the padded box. Every remaining box link is a tree-loop holonomy. The box cubical complex is simply connected; choose a finite plaquette filling of each of its finitely many tree loops, allowing conjugation and repeated plaquettes if needed. Unit norm of the conjugating matrices and product telescoping show that every gauge-fixed link deviation from identity is at most \(M_B\sqrt{E_B}\), where \(M_B\) is a fixed finite constant from these fillings and \(\|1-U_p\|^2=2D_p\). This works for both fields and makes no smallness claim on the exterior frames.

Choose \(\epsilon_B\) so that \(4M_B\sqrt{\epsilon_B}\) is strictly inside the literal donor-gap plaquette threshold and the corresponding link ball is geodesically convex in SU(2). Interpolate between the two gauge-fixed values of every differing link by its short geodesic, leaving the common fields outside and on the shell unchanged. Each varying face stays close enough to identity by four-factor telescoping; unchanged faces retain their original admission. Thus the actual Wilson donor is gapped all along this interpolation. Its integer overlap index is constant and gauge invariant. Contraposition: every accepted index-changing pair must start or end in a box with \(E_B\ge\epsilon_B\). This is an obstruction to changing index by a truly low local energy block, not an assumption about classical action-minimizing fields.

## Convert the barrier into an actual stationary absolute-law bound

Keep the chosen block label as part of the accepted pair measure. For each label, detailed balance with the exact Metropolis ratio makes this pair measure symmetric. Each single-endpoint marginal on \((U,\mathrm{label})\) is dominated by the original stationary \(\nu\) times uniform label; rejected/diagonal moves never change index. Thus
\[
 F_{\mathrm{index\ change}}
 \le 2\,E_{\nu,\mathrm{label}}{\bf1}_{E_B\ge\epsilon_B}
 \le \frac{2}{\epsilon_B}\,E_{\nu,\mathrm{label}}E_B.
\]
A fixed plaquette belongs to only a fixed number \(b_B\) of translated boxes, so the last expectation is at most \(b_B E_\nu E_W/V\). This gives the claimed \(C_B/\beta\) upper. There is no signed-weight Cauchy inequality, assumed independence, or control of the two topological sector pressures in this step. The bound is for a uniformly translated finite block; it does not imply a local energy estimate at one prescribed source-root label under a non-translation-invariant marked law.

The separate compact-implant and joint radial comparison supplies a lower \(e^{-CV}\) for accepted stationary flow between index zero and one nonzero index sector under a suitable fixed block proposal. Uniformly randomizing its translation loses a factor at most \(1/V\), absorbed in the exponential volume scale. Together this yields
\[
 e^{-CV}\lesssim F_{0\leftrightarrow j}\le F_{\mathrm{index\ change}}\lesssim C_B/\beta
\]
on the audited cofinal sequence (up to the harmless directed/undirected factor two). If both actual sector masses stay bounded below, their one-step mutual transition rates are \(O(\beta^{-1})\), and the sector-indicator Rayleigh quotient gives a matching mixing-time obstruction, not a full lower on spectral gap. Without prevalence, make no inference about relative directional rates or global mixing time. The upper uses only the known first energy moment; an exponential-in-\(\beta\) upper at fixed patch size would need additional actual absolute-source local energy control. No signed imbalance or score follows.
## Growing block side length

For a cubical padded box of side \(R=o(N)\) with a fixed-thickness safe outer shell, the preceding barrier can be made \(c/R^2\) rather than an unspecified fixed constant. Root at the lower corner. Choose a monotone rooted shell tree, because a boundary vertex with a zero coordinate can decrement another nonzero coordinate without leaving the shell, and a boundary vertex with a maximal coordinate \(R\) but all coordinates positive can decrement a different coordinate without losing membership. Attach interior vertices by successive decrements in the first coordinate until they meet the shell at coordinate zero. Every root path is monotone with length at most \(4R\).

For each positive edge \(x\to y\) in the box, the root-to-\(x\) tree path followed by that edge and the root-to-\(y\) tree path are two monotone words with the same endpoint. Treat each occurrence of a coordinate step as labeled by its ordinal number on its axis. Sort one word into the other by adjacent swaps of inverted steps. Each distinct-axis step pair swaps at most once, and its two ordinal numbers determine the corresponding plaquette coordinates in its two directions. Thus no elementary plaquette in the box is used more than once in the resulting strip, and its area is at most \(C R^2\). Telescoping and Cauchy–Schwarz now give the gauge-fixed edge bound \(\|1-U_e^{\rm gf}\|^2\le C R^2 E_B\). The two-endpoint no-index-change criterion therefore holds for \(E_B<c/R^2\) with \(c\) uniform. Since a plaquette belongs to \(O(R^4)\) translated boxes, the full accepted flow is \(O(R^6/\beta)\), vanishing for every \(R=o(\beta^{1/6})\). This is still only an upper: the known constructive lower is for a fixed compact core, though that core could be one component in a mixture of allowed blocks.

## Stronger growing-block ceiling from the actual local index density

The available uniform donor gap and finite-range Wilson donor imply an improved energy barrier independent of the block side length. Let \(H_U\) be the actual adjoint Hermitian donor, and \(q_U(x)=-\tfrac12\operatorname{tr}_{\rm spin,color}\operatorname{sgn}H_U(x,x)\), so that \(\sum_x q_U(x)\) is the actual integer overlap index. At the flat AP donor \(H_0\), \(q_0(x)=0\) by the spin trace of the Fourier sign. Uniformly on the admitted configurations,
\[
 |q_U(x)|\le C\sum_p e^{-c\,d(x,p)}D_p(U)+C e^{-cN}.
\]
Here all constants refer to the original donor mass and uniform gapped collar; its massless physical overlap need not have a gap.

For proof, gauge the link field by coordinate-order tree transport from \(x\) in a local cubical chart of radius a fixed fraction of \(N\), extending by arbitrary site frames elsewhere. The diagonal trace is gauge invariant. Denote the gauge-fixed adjoint link deviation by \(\delta_e=\|\operatorname{Ad}U_e-I\|_F\). For an edge at distance \(r\) from \(x\) inside the chart, the two root paths joined by the edge enclose a strip of \(O(1+r)\) plaquettes: take the final edge step past the higher-coordinate suffix of the root path. Positive/negative coordinate directions use their reversed elementary faces; at an axis crossing one step cancels. Every face in this strip is distinct and lies within distance \(C(1+r)\) of the root, since the suffix steps run along distinct consecutive lattice positions. Thus \(\delta_e^2\le C(1+r)\sum_{p\ {\rm on\ strip}}D_p\). Summing against \(e^{-cr}\), count at most \(C(1+r)^3\) edges in each shell, and any contributing edge for a fixed face has \(r\ge c'd(x,p)-C\). This gives \(\sum_e e^{-c\,d(x,e)}\delta_e^2\le C\sum_p e^{-c''d(x,p)}D_p+Ce^{-c''N}\), including far links by their uniform group bound.

Apply a fixed contour for the positive donor spectral projection, separated from the real spectra by the uniform gap. If \(R_U(z)=(z-H_U)^{-1}\), \(R_0(z)=(z-H_0)^{-1}\), and \(\Delta=H_U-H_0\), the exact, non-interpolative resolvent identity is
\[
 R_U-R_0=R_0\Delta R_0+R_0\Delta R_U\Delta R_0.
\]
Its two terms are controlled by the same exponentially weighted squared deviations. In the first term the flat \(R_0\) is color scalar, so taking the color trace on each modified hop gives \(\operatorname{tr}(\operatorname{Ad}U_e-I)=-\tfrac12\delta_e^2\) (also for the inverse hop), an exact SO(3) identity. Spin coefficients and AP seam phases are fixed and remain under the trace. Uniform Combes–Thomas bounds on the contour localize both outer legs. In the quadratic term, each modified hop is bounded by \(C\delta_e\); the kernel bound contains \(e^{-c[d(x,e)+d(e,f)+d(f,x)]}\). Apply \(2\delta_e\delta_f\le\delta_e^2+\delta_f^2\) and the uniformly summable exponential shells. Integration along the fixed contour proves the pointwise estimate. This uses neither interpolation of an arbitrary far gauge field to flat nor a perturbative series for its possibly small physical eigenvalues.

Now let two admitted fields agree outside a cubical block of physical link side \(R\ll N\). Their donor difference has support on \(O((R+1)^4)\) endpoint sites. The exact onefold resolvent identity shows that the relative diagonal trace outside the block padded by \(w=C_1\log(R+2)\) has total absolute value at most \(C(R+1)^4 e^{-c w}<1/4\), uniformly at large \(C_1\). Inside this first padded box sum the pointwise bound for both fields; omit plaquettes outside a second padding of width \(w\) using their uniform \(D_p\le2\), costing at most another \(1/4\) by increasing \(C_1\). The remaining exponentially weighted sum counts any retained plaquette with total weight at most \(C\) by summing over all \(x\). The \(e^{-cN}\) errors are negligible (increase \(C_1\) or leave additional slack in the two quarter bounds). Hence an integer index difference of magnitude at least one forces
\[
  E_{B_{\rm twice\ padded}}(U)+E_{B_{\rm twice\ padded}}(U')\ge c_0>0
\]
with \(c_0\) independent of \(R\).

Each fixed original plaquette is included in at most \(C(R+w+1)^4\le C'(R+1)^4\) translated twice-padded boxes: in each coordinate, the possible box origins occupy a consecutive interval of length \(O(R+w+1)\), including its periodic wrap, and there are only fixed face orientations. The marginal domination of the actual accepted pair measure then gives
\[
 F_{\rm index\ change}\le C(R+1)^4/\beta .
\]
Thus the true uniformly translated growing block proposal still has vanishing stationary topological flow for \(R=o(\beta^{1/4})\). This supersedes the \(R^6/\beta\) estimate for this supplier and uses the actual AP adjoint donor, not a geometric proxy for its signed index. No prevalence, stronger lower bound, or signed phase calibration follows.
