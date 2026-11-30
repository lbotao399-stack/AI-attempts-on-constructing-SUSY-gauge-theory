# Fourier contact of the two physical clovers throughout the one-loop subpole interval

Issue 149, B08.3. OpenAI Codex for Li Botao. Use the compatible even mesobox tilings, $K>0$ fixed, $\beta=4\log N/K=4/g^2$, and $-b/\beta\le m\le0$ for each fixed $b<b_{\rm pole}$. The [zero-penalty disk](subpole_fourier_scope.md) gives a fieldwise inverse bound up to $12G_4(0)$. On the full subpole interval the **integrated** lower bound is
$$
 \operatorname{Re}\big(\sigma\widetilde G_\sigma(p)\big)\ \ge\ c g^2 I_2                 \tag{1}
$$
at every allowed spacetime Fourier momentum $p$ and both temporal spins, for all sufficiently large compatible $N$. The left side is the Hermitian part in the electric and magnetic plane labels. The constant can be any fixed number below one eighth of the smallest limiting squared source norm in units of $g^2$. It is independent of $b$; the period threshold can depend on its strict margin. All contacts and the original signed gauge integration are retained.

## Finite-field variational estimate

Write $D=D_m$, $W=\operatorname{Re}D_0$ and let $\Phi$ be the [normalized physical plane source](physical_matsubara_spin_gram.md#the-original-spacetime-sources) with unit complex plane vector. Its spin columns are traced in every quadratic form below. Along an arbitrary sequence pass to a subsequence where the plane vector and momentum converge and the spin is fixed. The exact signed Fourier quadratic form is $\langle\operatorname{Re}(\Phi,D^{-1}\Phi)\rangle_m$. The [strict-margin marked-box theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_subpole_signed_chessboard.md) bounds the omitted absolute undivided contraction on marked fields, in signed-vacuum units, by $C_b\beta e^{-c_b\beta^2}$. The source has uniformly bounded norm on each field. On unmarked fields the vacuum is positive; write $\mathbb E_{\rm good}$ for its integral in the same signed-vacuum units. For fixed $\lambda,\theta,\eta>0$ depending on the margin, the [unmarked Wilson estimate (2)](../physical_period/subpole_winding.md#the-lifted-wilson-form-under-a-real-tilt) at zero tilt gives
$$
 H=\operatorname{Re}D+\lambda D^*D\ge Q=\theta W+\eta I/\beta.
$$
For $x=D^{-1}\Phi$ on these fields, $(x,Hx)=\operatorname{Re}(\Phi,D^{-1}\Phi)+\lambda\|\Phi\|^2$. In proving a finite lower limit one can take a subsequence with normalized real Fourier form bounded above. The source mean square is $O(g^2)$, so $\mathbb E_{\rm good}\|Q^{1/2}x\|^2=O(g^2)$ on this subsequence.

For any fixed real polynomial $P$ take $\xi=P(DD^*)\Phi$ and $z=D^*\xi$. The exact identity
$$
 Hz=D^*\big[(\operatorname{Re}D)\xi+\lambda DD^*\xi\big]
       +\tfrac12[D,D^*]\xi                                                   \tag{2}
$$
puts the only nonlocal error in the curvature commutator. From $(x-z,H(x-z))\ge0$, $Dx=\Phi$, and (2),
$$
 (x,Hx)\ge
 2\operatorname{Re}\big((\operatorname{Re}D+\lambda DD^*)\xi,\Phi\big)
 -(z,Hz)+\operatorname{Re}\big([D,D^*]\xi,x\big).                         \tag{3}
$$
The first two terms have finite spatial and temporal range for fixed $P$. The [exact Wilson replay](check_full_subpole_fourier_contact.py) checks (2), the positive remainder in (3), and the flat spectral trial on a nonnormal adjoint-link example.

## The commutator in the covariant Laplacian

Put $r=[D,D^*]\xi$. Then
$$
 \mathbb E_{\rm good}\|Q^{-1/2}r\|^2=o(g^2).                              \tag{4}
$$
Indeed $[D,D^*]$ is a sum of commutators of two covariant unit shifts. To see this write $D=m+W+S$, $S^*=-S$; then $[D,D^*]=2[S,W]$. The scalar spin coefficients of $W$ commute with the gamma matrices of $S$, and shifts along the same axis commute with their inverses. Each remaining difference of two paths consists of a transported adjoint plaquette minus the identity. In a local rooted tree frame its first-order coefficient acts by cross product with a linear Maxwell curvature. The vector $\xi/g$, after removing its deterministic plane-wave phase and volume normalization, has a limit given by a finite linear combination of translated Maxwell clovers. Consequently the local limit of $r/g^2$ with these same normalizations removed is an adjoint-valued quadratic polynomial in finitely many translated Maxwell curvatures. Its mean vanishes: global color rotations preserve the Gaussian law and the adjoint representation has no invariant vector. Equivalently the two-color contraction is proportional to the color identity and the cross product is antisymmetric.

All fixed polynomial moments in $W$ of the averaged spectral measure
$$
 d\nu_N(w)=g^{-4}\mathbb E_{\rm good}\big(r,d{\bf1}_{(-\infty,w]}(W)r\big)
$$
converge to the spectral moments of this centered quadratic field under the flat lattice half-Laplacian, with its limiting Fourier phase. For clarity, $W^j$ has fixed range at each fixed $j$. Expand its site average and the finite polynomial $P$ into paths. On their fixed patch each commutator contributes one plaquette chord and each endpoint clover contributes another. The [one-face exponential moment in the absolute physical law](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_subpole_curvature_clusters.md) bounds every fixed moment of every chord divided by $g$: take the face coupling tilt at half the stiffness and use the exponentially small seam and sign comparison. Hölder therefore gives uniform integrability for the four divided chords. Restore the marked event before using translation invariance; all *undivided* finite-path factors are bounded, so its cost after division by $g^4$ tends to zero. The [rooted joint Maxwell limit](one_loop_thermal_scalar.md#every-fixed-margin-below-the-one-loop-pole) now gives the claimed moment limits, including coincident plaquettes. For transport of a fixed local frame the tree-gauge links converge to the identity. Only the one linear factor per plaquette commutator and per clover survives.

The interval $0\le W\le8I$ is compact, hence these are weakly convergent finite measures. The stationary Maxwell curvature has bounded momentum-space covariance (the lattice exact-form projection). By Gaussian pair contraction, the covariance of the centered quadratic field has an absolutely continuous spectral measure: each of its terms is a convolution of two integrable Brillouin densities times finite translation phases. The subtracted mean accounts for the disconnected contraction. The pushforward by the flat multiplier $W(k)=\sum_\mu(1-\cos k_\mu)$ has zero mass at zero, since the preimage is a singleton even after translation by the external momentum. For fixed $\delta>0$,
$$
 \frac{\mathbb E_{\rm good}\|Q^{-1/2}r\|^2}{g^2}
 \le \frac4\eta\,\nu_N([0,\delta])+
       \frac{g^2}{\theta\delta}\nu_N([0,8]).
$$
Take the upper limit and then $\delta\downarrow0$. This proves (4). Cauchy–Schwarz against the energy of $x$ shows that the final term in (3), after integration, is $o(g^2)$.

## Limit of the local trial forms

Let $d\mu(k)$ denote the nonnegative spin-traced momentum measure of the limiting unit-normalized source $\Phi/g$ under the local Maxwell field, including the external phase. It has no point masses and its total is strictly positive uniformly over unit plane vectors, since the two blade groups have orthogonal internal temporal spins and each squared clover has nonzero Maxwell expectation. Put $s(k)=W(k)^2+\sum_\mu\sin^2 k_\mu$. The massless free Wilson symbol is normal, has real part $W(k)$ and squared modulus $s(k)I$. All local terms in (3) divided by $g^2$ have their flat Wilson–Maxwell limits by the same fixed-patch argument using two divided clovers. Take the polynomial $P_j(s)=[1-(1-s/64)^j]/s$ with its continuous value at zero. The resulting lower bound for the normalized real Fourier quadratic form is
$$
 \int \left(\frac{W(k)}{s(k)}+\lambda\right)
       [1-(1-s(k)/64)^{2j}]\,d\mu(k)-\lambda\int d\mu(k).               \tag{5}
$$
Indeed the two trial terms at a mode give $(W+\lambda s)(2P_j-sP_j^2)$. All modes have $0\le s\le64$ and $2W\le s\le8W$, by writing $\sin^2 k_\mu=2v_\mu-v_\mu^2$ with $v_\mu=1-\cos k_\mu\in[0,2]$. Sending $j\to\infty$ in (5) gives the lower limit $\int [W(k)/s(k)]\,d\mu(k)\ge\mu(\mathbb T^4)/8$. This proves (1) by subsequence compactness in the unit plane vector and the momentum. It also gives the individual free-contact lower limit for each converging choice of external data. The variational argument supplies a lower limit only.

Combining (1) with the [upper time moments, full-seam comparison and exact Fourier determinant](subpole_fourier_scope.md) extends their lower and quotient conclusions to every fixed $b<b_{\rm pole}$ on these tilings. In particular the signed fitting determinant divided by $2i\sin(p)|h|^2$ converges uniformly to one for the fermionic modes $0<|p|\le A/\beta^2$ at zero spatial momentum. The fitted Fourier mass quotient is $o_b(p^2\beta^2)$ there, so $N$ times that quotient tends uniformly to zero for $|p|\le A/(\beta\sqrt N)$. Here $h$ is the plus-spin full-source contraction. The original physical sign test still uses separation $N/3$ before either two-history product is formed.

## Complex frequency and the width of the fitting interval

At zero spatial momentum let $\mathcal G_\sigma(z)=\sum_{-N/2<l\le N/2}e^{-izl}G_\sigma(l)$ on the antiperiodic lift. It agrees with the thermal transform at each fermionic frequency. For fixed $0<c_0<b_{\rm pole}-b$ the lower bound (1) holds for $\sigma\mathcal G_\sigma(z)$ throughout $|\operatorname{Im}z|\le c_0/\beta$. To prove this, put the real phase of $z$ into the normalized source on the interval $J$ of the [tilted susceptibility calculation](critical_spin_susceptibility.md#critical-conjugation-on-the-original-gauge-field); divide its usual spatial normalization by $\sqrt{|J|}$. Conjugate $D$ by the real periodic tent of slope $\operatorname{Im}z$. The unmarked inequality $H\ge Q$ for this conjugated matrix holds by the same tilted Wilson estimate. Its difference from $D$ has norm $O_b(\beta^{-1})$. In (2) one may therefore replace its commutator applied to the fixed-polynomial source by the untilted commutator applied to the untilted polynomial source at a cost $O_{b,P}(g/\beta)$ in mean-square-root norm. The resulting $Q^{-1/2}$ cost is $O_{b,P}(g/\sqrt\beta)=o(g)$. The local finite-path and spectral-measure argument for the windowed source is unchanged: only $O_P(1)$ boundary slices enter each fixed moment, out of $|J|$; the uniform divided-plaquette moments bound their contribution. For a moment involving $W^j$ the boundary width may also depend on that fixed $j$. The variational lower limit follows as in (3)–(5).

Restore the exceptional terms pair by pair before translating the time window. The full contraction has triangular weights $(1-|l|/|J|)_+$ at the biased phase. Their removal changes it by $o(g^2)$ uniformly: for $c_0<c_1<b_{\rm pole}-b$ the [biased two-row cofactor estimate](../physical_period/subpole_winding.md#the-lifted-wilson-form-under-a-real-tilt) at $c_1/\beta$ on either orientation, for extended unit sheet rows, costs $C_b\beta$ per pair of sheets. The difference is bounded by $C_b \beta |J|^{-1}\sum_l |l|e^{-(c_1-c_0)|l|/\beta}$ and an exponentially small midpoint tail. This is $O_b(\beta^3/N)=o(g^2)$. Thus the finite analytic matrix on the stated strip has positive definite Hermitian part and no zero determinant.

Write $A(z)=\mathcal G_+(z)$, $u=(1,1)^T$, $w=(1,-1)^T$, $h(z)=u^*A(z)u$, $f(z)=u^*A(z)w$. In the original ensemble the time rows are real and the mixed entries equal under interchange, so $A(0)$ is real symmetric, $f$ is the difference of the two plane diagonals, and $A(-\bar z)=\overline{A(z)}$. The seam comparison at the periodic zero momentum gives $f(0)=O(N^{-D})$ for each fixed $D$. By (1) $h(0)\ge c g^2$, while the zeroth absolute time moment gives $w^*A(0)w=o_b(\beta g^2)$. In particular
$$
 \rho=\sqrt{w^*A(0)w/h(0)}=o_b(\sqrt\beta).
$$
Normalize the analytic matrix by $B(z)=A(0)^{-1/2}A(z)A(0)^{-1/2}$. Its constant coefficient is $I$. On a circle of radius $r=c_0/(2\beta)$ each Taylor coefficient $B_j$ at degree $j\ge1$ satisfies $\|B_j\|\le2r^{-j}$. Indeed $B_jr^j$ is twice the normalized Fourier integral of $e^{-ij\alpha}\operatorname{Re}B(re^{i\alpha})$. Cauchy–Schwarz in this positive matrix weight gives the bound since its circular mean is $I$. Summing the coefficients for real $|p|\le r/6$ gives $|h(p)|\ge h(0)/2$ and
$$
 \frac{|\operatorname{Im}h(p)|}{h(0)}\le C_b\beta |p|,\qquad
 \frac{|\operatorname{Im}f(p)|}{h(0)}\le C_b\rho\beta |p|,\qquad
 \frac{|\operatorname{Re}(f(p)-f(0))|}{h(0)}\le C_b\rho\beta^2 p^2 .
$$
The last estimate uses the reality of the even Taylor coefficients and the imaginary odd ones. Therefore at all fermionic $0<|p|\le A\beta^{-5/4}$ the actual relative correction $\operatorname{Re}(\bar h f)/|h|^2$ is $o_b(1)$, uniformly for fixed $A$. The fitting determinant there divided by $2i\sin(p)|h|^2$ tends to one. Its Fourier mass quotient is $o_b(p^2\beta^{3/2})$ from the exact numerator $-2i\sin^2(p)\operatorname{Im}(\bar h f)$. Thus $N$ times this quotient tends uniformly to zero for $|p|\le A/(\beta^{3/4}\sqrt N)$, an interval containing $A\sqrt N/(\pi\beta^{3/4})+O(1)$ signed thermal modes.

## Exponential localization of the inverse integrated clover matrix

Keep the spatial displacement of the two local clovers as well. Write $G_\sigma(x)$ for the corresponding origin-averaged two-by-two kernel on the physical torus; its spatial sum is the preceding time kernel. Extend its Fourier transform by the finite sum over the centered cell in all four coordinates, retaining the lifted temporal sign. For each $c<b_{\rm pole}-b$, the same coercivity bound holds for all complex four-momenta with $|\operatorname{Im}z|_2\le c/\beta$. To see this use the product of four half-circle intervals as the source support, normalized by the reciprocal square root of its volume. For a site $y$ conjugate by the exponential of $\sum_\mu(\operatorname{Im}z)_\mu d_N(y_\mu)$, where $d_N$ is periodic distance from zero. The [four-axis Wilson inequality](../physical_period/subpole_winding.md#the-lifted-wilson-form-under-a-real-tilt) applies because the Euclidean length of the four slope budgets is at most $c/\beta$. The perturbation of $D$ has norm $O_b(\beta^{-1})$. For fixed local moments only $O_{P,j}(N^{-1})$ of the source sites belong to boundary layers. Hence the same commutator and variational argument gives a positive lower bound on this tapered full transform. Restore the exceptional terms before translating pairs, using at most $N^8$ pairs and the deficit between $c$ and a fixed $c_1<b_{\rm pole}-b$. For the untapered transform the [single-site cofactor bound](../physical_period/subpole_winding.md) at $c_1/\beta$ controls each local pair in norm by $C_b e^{-c_1|x|_{\rm per}/\beta}$. The product of four triangular weights has error at most $C|x|_{\rm per}/N$ in the centered cell. Summing the biased errors costs $O_b(\beta^5/N)=o(g^2)$, proving the tube bound.

Thus convolution by $\sigma G_\sigma$ is invertible on the physical space of two plane components at each lattice site. Let $K_\sigma(x)$ denote the kernel of its convolution inverse; the gauge and gluino integrations precede this inversion. For every fixed $0<c<b_{\rm pole}-b$,
$$
 \|K_\sigma(x)\|\le C_b g^{-2}\exp[-c|x|_{\rm per}/\beta].                 \tag{6}
$$
Indeed throughout any strictly smaller tube the inverse finite Fourier matrix has norm at most $C_b/g^2$ by its accretivity. Its continuous torus Fourier coefficient at $d\in\mathbb Z^4$ is bounded by $(C_b/g^2)e^{-c_1|d|/\beta}$ after shifting the integration torus by $i c_1 d/(\beta |d|)$ in the inverse-transform convention, with $c<c_1<b_{\rm pole}-b$. The coefficient at $d=0$ uses the real contour. Sampling this analytic matrix on the allowed four-momentum grid gives the absolutely convergent image sum at $x+Nn$, $n\in\mathbb Z^4$, with sign $(-1)^{n_0}$. Since $|x+Nn|\ge|x|_{\rm per}$ and $N/\beta\to\infty$, the image sum of $\exp[-(c_1-c)|x+Nn|/\beta]$ is uniformly bounded. This proves (6), in particular at time $N/3$. The inverse in (6) acts on the complete spacetime correlator. Inverting the two-by-two matrix at the single displacement $N/3$ is a different operation.

At the fixed positive endpoint $m=1/2592$, the inverse kernel also obeys
$$
 \|K_\sigma(x)\|\le C_{m,c}\,\beta g^{-2}
 \exp[-(\log(1+m)+c/\beta)|x|_{\rm per}],
 \qquad 0<c<\frac{4803}{10000(1+m)^2}.                                  \tag{7}
$$
Use the [four-direction forest and bond bound (3)](../physical_period/euclidean_winding.md#a-bond-identity-for-the-wilson-tilt). At every strictly smaller admissible slope the tilted $D$ on unmarked fields has real part at least $\eta I/\beta$ with fixed $\eta>0$, and norm bounded above independently of the period. Congruence therefore gives $\operatorname{Re}D_{\rm tilted}^{-1}\ge c_{m,c}I/\beta$. The good-event expected clover square on the half-cube is at least a positive constant times $g^2$, by the positive-endpoint Maxwell comparison; deleting the unweighted exceptional set costs $O(N^{-A})$ for every fixed $A$. The bordered determinant at a slightly larger slope retains its exponential on the exceptional weighted pairs and the defect exponential moment with a mandatory mark is superpolynomially small. Restoring all pairs and removing the product of triangular weights costs $O(\beta^5/N)=o(g^2/\beta)$, using the fixed margin between the two coefficients of $1/\beta$. Hence $\operatorname{Re}(\sigma\mathcal G_\sigma)\ge c_{m,c}g^2 I/\beta$ throughout this tube. Contour translation and antiperiodic periodization as in (6) prove (7).
