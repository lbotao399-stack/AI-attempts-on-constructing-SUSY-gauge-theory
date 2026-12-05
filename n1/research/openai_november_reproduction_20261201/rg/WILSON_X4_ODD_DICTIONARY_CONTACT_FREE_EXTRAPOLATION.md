# Wilson X4: a single physical odd dictionary and contact-free clock extrapolation

## Inputs and scope

Follow PR #268 rubric X4 (native graded supported tests, joint volume limit, selected sector, contacts separately), the approved Wilson B02/B04 source and reflection map, and PR #268's native AP collar, energy and canonical source notes. Use only the actual Wilson–Majorana history \((m_N,\beta_N,a_N)\), periodic gauge links, one ordinary AP Majorana trace, and the physical Gauss sector. The result is a uniform comparison once a specified native two-anchor estimate is supplied, not a new X3/X4 closure.

## 1. A fixed physical dictionary with a genuine uniform interacting bound

Let \(p_{x,c}=d(f_{x,c})+d(f_{x,c})^\dagger\), \(c=1,2,3\), for the canonical slice CAR at fixed real unit spin and spatial coordinate \(x\). The \(d\)-map is the accepted original coherent map with \(b^{1/2}\)-dressed coordinate rows and exact CAR. Set
\[
B_x=i p_{x,1}p_{x,2}p_{x,3}.
\]
Each \(B_x\) is a single-slice physical odd Hermitian unitary: distinct color rows anticommute, and gauge transformations rotate the three rows by the adjoint \(SO(3)\) matrix of determinant one at the site. Different sites' blades anticommute because nine distinct odd exchanges are required. In the actual coherent Grassmann chart use the antinormal representative with all authentic CAR terms; there is no literal product on the reflection plane.

Fix finitely many real independent smooth spatial test profiles in one physical compact region, and on each aligned cutoff sample them with Riemann weights \(f_{i,N}(x)\) (e.g. \(a_N^{3/2}\) times their sampled values, renormalized on the fixed finite-dimensional profile span). Let
\[
M_{i,N}=\sum_x f_{i,N}(x) B_x,\quad
(Q_N)_{ij}=\sum_x f_{i,N}(x) f_{j,N}(x).
\]
For real \(v\), \(M_N(v)^2=(v^\mathsf TQ_Nv)I\) exactly, hence \(\|M_N(v)\|_\infty^2=v^\mathsf TQ_Nv\). The Gram formulas below are for the real symmetric part, i.e. the real Hilbert-space inner product of the native complex half amplitudes. For an unsymmetrized complex Gram one can instead bound the squared operator norm by \(2v^*Q_Nv\) by separating real and imaginary coefficients. Gauge invariance, adjoint and CAR identities do not require a gauge-field positivity assumption.

For a common compact mass cap inside \(m>-1\), the accepted binomial approximation of \(b^{1/2}\) by \(R\)-hop rows has uniform operator-norm error \(O(q^{R+1})\), \(q<1\). With fixed source degree three, the difference in any blade's source map is \(O(q^{R+1})\), using the prescribed completed source representative rather than changing its contact constants. There are \(O(a_N^{-3})\) spatial sites in the fixed physical support. The triangle bound on the difference of the smeared marks is then \(O(a_N^{-3/2}q^{R+1})\) times the coefficient norm. Taking \(R=O(\log(1/a_N))\) with a sufficiently large coefficient makes this error smaller than any prescribed power of \(a_N\) and gives a shrinking physical support rind on the same slice. Use the same profiles and gauge-covariant row construction on successive compatible cutoffs, not a moving optimized source at each volume.

Normalize \(S=T/\|T\|\), \(H=-a_N^{-1}\log S\), \(\mathcal Z=\operatorname{Tr}_{\rm phys}S^{N_t}\), \(g=N_ta_N/2\). For \(0<u<g\) set
\[
\Phi_u(v) = \mathcal Z^{-1/2}e^{-uH} M_N(v) e^{-(g-u)H},\qquad
\Gamma(u)=\Phi_u^*\Phi_u.
\]
Zero transfer endpoints drop at every strictly interior cut, as in the registered native AP chart. These are the actual normalized reflected Gram matrices, including coherent order reversal and both thermal arcs. For a single sheet with no additional transfer width, Schatten Hölder with \(p=N_ta_N/u,\ q'=N_ta_N/(g-u)\) gives
\[
0\preceq \Gamma(u)\preceq Q_N
\quad (0<u<g)
\]
uniformly in admissible mass, coupling, and surrounding volume. Indeed \(1/p+1/q'=1/2\) and the Schatten product of the two native powers contributes exactly \(\mathcal Z^{1/2}\) upstairs. No lower estimate for \(\mathcal Z\) or comparison to a fixed gauge background is used. Mixed inner products of the same dictionary at \(u,v\) equal the Gram at their midpoint using \(\Phi_v=e^{-(v-u)D}\Phi_u\), where \(D=H_L-H_R\) on Hilbert–Schmidt space.

## 2. Sharp matrix extrapolation forward in positive time

Fix strictly separated admissible anchor positions \(u_0<u_1\), \(\Delta=u_1-u_0\), and an admissible target \(u=u_0+r\Delta\) with \(r\ge1\). It suffices to use original integer clocks, rounding by the measured cutoff positions; fractional transfer powers are only optional comparisons on the interior. Quotient the common nullspace of \(\Gamma\), or assume a positive lower anchor. In the physical spectral representation set \(X=e^{-2\Delta D}\) and \(V=\Phi_{u_0}\Gamma(u_0)^{-1/2}\), so \(V^*V=1\). Then, for \(1\le r\le2\),
\[
\boxed{\quad
\Gamma(u)\succeq
\Gamma(u_0)^{1/2}
  \left[\Gamma(u_0)^{-1/2}\Gamma(u_1)\Gamma(u_0)^{-1/2}\right]^r
\Gamma(u_0)^{1/2}.\quad}
\tag{1}
\]
For \(r=2\) the exact positive excess in normalized coordinates is \(V^*X(1-VV^*)XV\). For \(1<r<2\), \(x^r\) is a positive multiple of \(\int_0^\infty t^{r-2}x^2/(x+t)\,dt\). Use \(x^2/(x+t)=x-t+t^2/(x+t)\) and the compressed inverse inequality \(V^*(X+t)^{-1}V\succeq(V^*XV+t)^{-1}\), which follows from the Schur complement or variational inverse formula. For unbounded \(X\), apply this first to bounded spectral caps, then take the increasing caps and use finite target moments and finite-dimensional norm convergence of the compressed first moment. No original \(T^{-1}\) or extra measured contact is invoked. The relative matrix exponent cannot be asserted for \(r>2\): for the real isometry \(V=\frac13\left(\begin{smallmatrix}1&2\\2&1\\2&-2\end{smallmatrix}\right)\) and \(X=\operatorname{diag}(1,2,3)\), the \(r=3\) difference is \(\frac1{27}\left(\begin{smallmatrix}0&-8\\-8&68\end{smallmatrix}\right)\) with negative determinant. These positive eigenvalues can be realized as distinct graded left/right energy gaps in a finite trace; the counterexample is to a universal compression rule, not the actual interacting model.

For every \(r\ge1\), scalar Jensen on each real contrast yields
\[
v^\mathsf T\Gamma(u)v\ \ge
\frac{[v^\mathsf T\Gamma(u_1)v]^r}
     {[v^\mathsf T\Gamma(u_0)v]^{r-1}}
\quad\hbox{when the denominator is positive}.
\tag{2}
\]
This lower is sharp for a single gap; the power penalty cannot be avoided using only those two scalar clocks without additional physical information. In particular, with any prescribed physical positive scale \(R_N\), if
\[
\Gamma(u_0)\preceq C R_N,\qquad
\Gamma(u_1)\succeq c R_N \quad(c,C>0\hbox{ uniform}),
\]
then \(\Gamma(u)\succeq c(c/C)^{r-1}R_N\), uniformly when the extrapolation ratio \(r\) is bounded. On the earlier-to-midpoint half of the AP chart these Hermitian marks also give decreasing \(\Gamma(u)\) in Loewner order, by pairing the two thermal orientations into a cosh of the gap.

## 3. Continuity on the same physical chart

If \(u-\delta,u+\delta\) are interior and both their Grams are bounded by \(C R_N\), then spectral calculus gives
\[
-\frac{\Gamma(u-\delta)+\Gamma(u+\delta)}{e\delta}
\preceq \Gamma'(u)\preceq
\frac{\Gamma(u-\delta)+\Gamma(u+\delta)}{e\delta}.
\]
Use \(\sup_{x\ge0}2x e^{-2\delta x}=1/(e\delta)\) separately for each sign of \(D\). This makes the normalized Gram uniformly Lipschitz on an interior physical compact whenever the smaller collar bounds hold. The universal \(Q_N\) from Section 1 gives this immediately before any additional physical rescaling; with a matched-scale anchor upper and the left-half monotonicity it also gives uniform renormalized continuity on interior compact charts to its right. Midpoint identities give the corresponding mixed-Gram continuity for the actual translated words. None of these comparisons applies at the literal fixed-plane coincidence; the contact prescription remains a separate question.

## 4. Exact remaining physical estimate

The native missing input for this particular dictionary is an absolute lower bound at **one** already-positive physical anchor and an earlier-to-later ratio bounded in the same contrast subspace, or equivalently the two displayed scale inequalities after choosing a physical \(R_N\). The bare operator bound \(\Gamma\preceq Q_N\) alone is not an upper bound in an arbitrary renormalized physical scale. For a cubic with canonical engineering dimension \(9/2\), the \(\ell^2\)-normalized spatial smear would at tree level correspond to an additional amplitude factor \(a_N^{-3}\), i.e. bare Gram scale \(a_N^6\); anomalous and operator mixing corrections must come from the specified trajectory. Nothing assigns that renormalization here. Without the matching ratio estimate, an absolute microscopic lower can extrapolate to the wrong power. For a source whose two measured clocks are only \(\Delta\) microscopic apart and a macroscopic target, the sharp bound forces \((u-u_1)\log(C/c)/\Delta\) bounded to prevent exponential suppression. This is a native divided log-clock bound at the physical time scale, not a fixed-cutoff positivity identity.

The known strictly subpole suppression and growing submacroscopic AP suppliers in PR #268 do not deliver either a physical absolute seed or the necessary scale-ratio control. Compatible tuned mass history remains essential. Even with these two anchor estimates, common mixed cutoff/volume convergence and sector selection are separate X4 prerequisites. No score change.

