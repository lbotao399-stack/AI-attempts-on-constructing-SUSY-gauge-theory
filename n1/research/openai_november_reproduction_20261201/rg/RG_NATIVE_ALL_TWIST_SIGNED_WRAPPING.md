# Full magnetic/electric wrapping suppression on the native signed strict strip

Let \(N\) be the original isotropic period, \(\beta=4\log N\), and \(m\) be on the bounded strict strip where the unblocked angular restoration theorem applies. Use the physical Wilson–Majorana Gaussian integral with its source-independent original orientation, Haar normalization and original antiperiodic spin structure \(s_{\mathrm{AP}}\). A general fermion spin structure \(s\subset\{0,1,2,3\}\) differs by signs on entire seams in its AP directions. Write \(Z_{\eta,s}\) for the physical signed vacuum with any closed \(\mathbb Z_2\) plaquette twist of class \(\eta\). Neither twist nor comparison spin structure changes the adjoint gauge links. No claim is made on the actual tuned trajectory that leaves the admitted strip.

## 1. Arbitrary twist classes by successive genuine transfer cuts

Pick a coordinate \(\tau\). Every class has the direct-sum decomposition
\[
 \eta=[d\tau]\wedge\xi+\zeta,\qquad
 \xi\in H^1(\mathbb T^3;\mathbb Z_2),\quad
 \zeta\in H^2(\mathbb T^3;\mathbb Z_2).
\]
Put the central electric part on a single \(\tau\)-cut and extend the spatial magnetic representative of \(\zeta\) identically to every \(\tau\)-slice. Such cochain representatives exist as the products of the corresponding one-axis seam cuts. Altering either representative by an exact cochain is precisely a central fundamental-link change of variables, keeping Haar and the adjoint fields unchanged. Work with **all original lengths**. A coordinate permutation rotates the gamma conventions; the standard Majorana phase is pinned by the same positive diagonal anchor. One can choose a proper signed permutation if necessary.

In the canonical native transfer \(T=A^{1/2}KA^{1/2}\), \(A=vF\) and \(v\) is the spatial gauge weight (see finite_interfaces/original_graded_clover_reflection.md). The static spatial representative changes just the positive function \(v\) to \(v_\zeta\). The temporal kinetic kernel \(K\), spatial adjoint Wilson slice and \(F\) are unmodified, except for the prescribed spectator spatial fermion seam signs; the latter remain orthogonal signed translations and the slice lower bound is the same. Thus \(T_{\tau,\zeta}\) is still positive, gauge projected, parity commuting and has a finite thermal trace. In particular no positivity assumption about a fieldwise Pfaffian enters. Multiplication of spatial links by the spatial closed center cocycle \(\xi\) preserves every spatial plaquette (including its fixed twist sign), adjoint matter and the Gauss law. Its action \(\mathcal U_\xi\) is unitary. The cut only glues the last temporal kernel by \(\mathcal U_\xi\). For AP along \(\tau\) the coherent closure is ordinary trace; for periodic it is supertrace, equivalently insert the unitary \((-1)^F\). Hence for all spectator spin signs \(s\)
\[
 |Z_{\eta,s}|
 =\left|\operatorname{Tr}(T_{\tau,\zeta}^N
        \mathcal U_\xi[(-1)^F]^{\mathbf 1_{\tau\notin s}})\right|
 \le \operatorname{Tr}(T_{\tau,\zeta}^N)
 =Z_{\zeta,s\cup\{\tau\}}.
\]
There is no rotation of a periodic time supertrace into an ordinary trace without the stated parity insertion. In particular the already fixed original AP coordinate, if now spatial, stays AP. Successively choose up to three axes, deleting every remaining twist component involving that axis. Every class of \(H^2(\mathbb T^4;\mathbb Z_2)\) is removed this way, also rank-four mixed classes. The right-hand side is bounded by a zero-twist partition at a spin structure \(s'\supseteq s\). Absolute values can be inserted at each iteration; the previous right side is itself a positive ordinary trace in its last transfer realization. No ultraviolet scaling and no arbitrary tester positivity are used in this comparison.

## 2. Angular spin-structure comparison without a seam area error

The native unblocked angular mass augmentation adds the same bounded diagonal mass field for every spin structure at a fixed adjoint history. Indeed each local open angular box is smaller than a torus period. Each spectator \(\pm1\) seam in the box can be removed by rephasing its fermion variables there, so the internal Neumann spectral flags, their masses and the accretive donor bound are exactly identical. The signs enter only nearest-neighbor hops. The same heat-diagonal comparison uses the absolute norm of the hopping transport, unchanged by a central sign. Let \(A_s\) be this augmented Dirac operator; its dimension is \(D=12N^4\), and for a fixed finite absolute \(C\) and \(h=h_*/\beta>0\)
\[
 \|A_s\|\le C,\qquad \operatorname{Re}A_s\succeq h I.
\]
The first follows directly from the finite Wilson hopping degree and bounded augmentation. Set \(B_s=I-h A_s/C^2\) and \(r=(1-h^2/C^2)^{1/2}\). For every vector \(v\), expansion of the squared norm gives \(\|B_s v\|^2\le r^2\|v\|^2\). The absolutely convergent determinant identity has the same real log branch for all spin structures:
\[
 \log |p_{+,s}|={D\over2}\log(C^2/h)
       -{1\over2}\operatorname{Re}\sum_{k\ge1}{\operatorname{tr}B_s^k\over k}
       +\text{common normalization}.
\]
Angular orientation is positive: the straight interpolation to a positive real diagonal retains accretivity and Majorana reality and pins the common diagonal sign. For \(k<N\) no path in a traced product can wind even once in any coordinate. A closed contractible path has even seam parity in every coordinate, independently of all colors, clover-free onsite mass symbols or starting sites. Therefore \(\operatorname{tr} B_s^k\) is exactly spin-independent for \(k<N\). The interval after that is controlled by
\[
 \big|\log(p_{+,s'}/p_{+,s})\big|
 \le {D r^N\over N(1-r)}
 \le {2D C^2\over N h^2}\exp[-N h^2/(2C^2)].
\]
This holds fieldwise on the original fine fields without removing a seam neighborhood, replacing a Wilson hop or using translation symmetry of the gauge field. In particular the spin defect is smaller than every power of \(N^{-1}\). The bound compares unblocked angular Pfaffians only; no finite-range claim for terminal lifted precisions is needed.

The unblocked signed angular restoration, including its absolute \(L^1\) estimate, is uniform under both choices. For spin signs the internal flags are unchanged as above, the local heat comparison uses signed isometries, and each hop variation has the same operator norm. For a closed gauge twist a one-link Wilson staple is again \(e^{u\cdot q}\) with \(\|u\|\le6\beta\); the angular trial-direction forest proof uses just that bound and is valid even when signed plaquette staples cancel. Gauge invariance and primitive-free nearest-neighbor control are retained. Thus if \(p_s\) is the original signed sea,
\[
 \int e^{-S_\eta}\left|p_s-p_{+,s}\right|
 \le \epsilon_N \int e^{-S_\eta}p_{+,s},
 \qquad \epsilon_N=O(e^{-c\beta^2}),
\]
as in the donor proof, for all finitely many twists and spin structures with a common strict margin. Combining transfer and the pointwise spin bound yields
\[
 \int e^{-S_\eta}|p_{s_{\mathrm{AP}}}|
 \le (1+O(\epsilon_N)+O(\varepsilon_{\mathrm{spin}}))\, Z_{0,s_{\mathrm{AP}}},
 \qquad
 \varepsilon_{\mathrm{spin}}={2DC^2\over Nh^2}e^{-Nh^2/(2C^2)} .
\]
The same estimate for \(p_{+,s_{\mathrm{AP}}}\) follows without taking an absolute value. The restoration errors multiply the partition comparison, not the later small event probability.

## 3. Peierls deletion without a contractible-background factor

At fixed adjoint links write \(\kappa_p=\mathrm{ReTr}(\widetilde U_p)/2\) for representative fundamental lifts, \(b_p=\operatorname{sgn}\kappa_p\), with any deterministic tie convention. Assume \(db=1\) and \([b]=\eta\ne0\). The actual center labels have all exact plaquette signs with the same multiplicity. After dividing by the common product-maximal weight, the untwisted center sum runs over closed dual sign-defect surfaces of class \(\eta\), each with weight
\[
 w(S)=\exp[-2\beta\sum_{p\in S}|\kappa_p|].
\]
The \(\eta\)-twisted sum in the same units runs over class zero. No independent plaquette law is posited. Decompose an untwisted defect surface into dual edge-connected components. Each is closed. Delete every component of nonzero class. What is left has class zero, hence is a term of the twisted sum with exactly the product weight of the retained plaquettes. Per fixed remainder the original configurations inject into finite nonempty sets of possible deleted components. Dropping their mutual exclusions only increases the sum. Thus, with \(r=\sum_{C\ {\rm connected,\ closed},\ [C]\ne0} w(C)\), the exact fiber ratio is bounded by \(\exp(r)-1\). There is no summation or loss for contractible components, and no estimate on their magnitudes is needed for this bound.

In fact it suffices for the chosen adjoint history to have \(\sum_{p\in C}|\kappa_p|\ge c|C|\) for every connected closed wrapping \(C\), for any fixed \(c>0\). This allows arbitrarily weak individual plaquettes as long as no wrapping surface has deficient mean. In particular the previous all-\(|\kappa_p|\ge c\) hypothesis suffices. A simple certified sufficient alternative is that fewer than \(\alpha N^2\) plaquettes have \(|\kappa|<c_0\), giving \(c=(1-\alpha)c_0\); coverage of this condition under the native law is not assumed. Each nontrivial component has at least \(N^2\) plaquettes by the parallel-coordinate-cycle count. The same dual degree and rooted depth-first count as in RG_NATIVE_FUNDAMENTAL_WRAPPING_SUPPRESSION give
\[
 r\le{6N^4\over400}\frac{(400e^{-2\beta c})^{N^2}}{1-400e^{-2\beta c}}
\quad (400e^{-2\beta c}<1).
\]
This counting proof uses a sharper range in fixed \(c\) than the earlier contractible background route.

For the actual signed normalized measure, multiply the fiber inequality by the **absolute original sea** \(|p_{s_{\mathrm{AP}}}|\), which is center blind even at a zero or sign change, integrate out the original adjoints, then use §2. Consequently the original signed event with any gauge test \(|O|\le1\) (even if that test itself is center sensitive) obeys
\[
 \left|\frac{\int e^{-S_0}p_{s_{\mathrm{AP}}}
       \mathbf 1_{G_\eta(c)} O}{Z_{0,s_{\mathrm{AP}}}}\right|
 \le (1+O(\epsilon_N)+O(\varepsilon_{\mathrm{spin}}))(\exp(r)-1).
\]
Here \(G_\eta(c)\) is the event of closed preferred signs of class \(\eta\) and the above wrapping mean condition. Equivalently the absolute signed measure of this event obeys the same estimate. It is an **area-scale native signed** bound for all magnetic, electric and mixed classes, not a positive-donor estimate plus additive restoration error. The finite union over 63 classes retains the rate \(\exp[-8cN^2\log N+O(N^2)]\). The same result applies to the unblocked positive angular law, and the earlier deep-to-unblocked positive law ratio \(e^{2K_L}\) transfers it to retained-zero positive histories for \(L\gg\sqrt N\), on their same normalized primitive kernels, but no comparison of their signed absolute likelihood was used here.

Low-mean wrapping surfaces and preferred-sign nonclosure remain open on the physical strict strip. Unbounded original source marks, arbitrary tilted tester weights, signed retained contacts, actual critical tuning, and any scoring increment are not asserted.
