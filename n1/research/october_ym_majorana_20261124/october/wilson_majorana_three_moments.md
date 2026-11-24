# Three exact moment cancellations in the positive-mass Wilson–Majorana gauge response

Wilson–Majorana route, flat gauge response at fixed cutoff. Human operator Li Botao. Research author OpenAI Codex. The October mathematical input is `YM.WilsonBulk.normalized` from commit `b379615f559643d30b49fb2e05e1efb83d755fc8`. The Wilson action, Majorana orientation, temporal spin sign and hopping convention are those of the SUSY repository at `b43e1d592b5721c401579274741b8564e5778a1b`. [October theorem, lines 23–51](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/WilsonBulk/Vacuum/Quadratic.lean#L23-L51) · [Wilson–Majorana regulator, §1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b43e1d592b5721c401579274741b8564e5778a1b/n1/research/stage30_20261124/wilson/axial_mass/thermal_mass_endpoint.md)

## The October input

Let \(d\) be the lattice coboundary from oriented links to plaquettes on \(\mathbb Z^4\). For real translation-invariant plaquette kernels \(P,Q\), assume that each entry is absolutely summable with the weight \(e^{\sigma|z|_1}\), \(\sigma>0\), and that their sums over offsets coincide entrywise. The October theorem gives, for every link-type pair and every polynomial \(p(z)\) of total degree at most two,

$$
\sum_{z\in\mathbb Z^4} [d^T(P-Q)d](z)\,p(z)=0.                      \tag{1}
$$

The source states this as `Blind 3`, defined using three successive forward differences. The sum is absolutely convergent. In momentum space the three factors are the two coboundaries, both zero at the origin, and \(\widehat P-\widehat Q\), also zero there. No pure-gauge coupling trajectory enters these hypotheses. [Blind definition](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/WilsonBulk/Grid/Blind.lean#L24-L30)

## The actual Majorana Hessian for every positive bare mass

Take \(m>0\). From the exact Wilson action let

$$
V=\frac14\sum_{\mu=0}^3\left[\frac{1-\gamma_\mu}{2}T_\mu+
                      \frac{1+\gamma_\mu}{2}T_\mu^\dagger\right],
\qquad q=\frac4{4+m}=8\kappa,\qquad D_W(m)=(4+m)(I-q V).
$$

Each summand before the factor \(1/4\) is unitary by orthogonality of the two spin projectors. Thus \(\|V\|\le1\) for *every* compact link field, with the thermal seam retained on finite tori. With the fixed large-positive-mass orientation, the gauge-dependent part of the negative logarithm of the normalized Majorana Pfaffian is exactly

$$
\frac12\sum_{n\ge1}\frac{q^n}{n}
\sum_x\operatorname{tr}_{\rm spin,adj}(V^n)_{xx}.                 \tag{2}
$$

The suppressed additive term is independent of the gauge links. On the cover use the local trace at each root \(x\) in (2); the absolute bound per root is \(6\sum_{n\ge1}q^n/n\). For tori exhausting the cover, compare periodic extensions whose link values agree on each specified rooted ball once that ball embeds. For any fixed truncation \(n\le n_0\), every contributing walk is then contractible as a loop in the torus and its thermal winding parity is even. The torus and cover rooted traces agree through that truncation. Each rooted scalar tail is bounded by \(6\sum_{n>n_0}q^n/n\); the Hessian tail below has the corresponding uniform polynomial factor on embedded coefficients. Finite winding paths remain in the full finite-volume sum. Formula (1) is asserted on the cover.

At trivial links, the Hessian of the rooted trace in (2) has support among the links in a radius-\((n+1)\) box. Each mixed entry has magnitude at most \(12 n^2\) in color directions whose adjoint generators have operator norm at most one. For a selected link, the first and mixed second exponential derivatives have operator norm at most one, the latter by the symmetrized product formula at the identity. The corresponding derivatives of \(V\) obey the same bounds by the triangle inequality and the factor \(1/4\). Differentiating \(V^n\) gives at most \(n(n-1)+n=n^2\) terms, and its rooted trace runs over four spin and three adjoint color components. In particular the estimate does not sum the norms of individual hopping paths. The rooted trace is real by \(\gamma_5\)-Hermiticity and is invariant under all lattice gauge transformations.

For each root, restrict first to any fixed pair of color directions. The first derivative of each rooted trace at trivial links vanishes: each link derivative would be an invariant linear functional on the adjoint representation of \(SU(2)\). Differentiating its exact local gauge invariance now makes its Hessian vanish if either link variation is a gradient. To provide an exponentially summable *curvature* kernel, the following local filling controls its support and cost.

Choose the coordinate-order path from \(x\) to every vertex in the box. Its line sum defines the scalar potential at that vertex for each color component. For each oriented edge \(e\), subtract the potential difference from its link variation. The residual is the line integral on the closed loop consisting of the two coordinate paths and the edge. Sorting distinct-axis steps into coordinate order and canceling opposite steps fills this loop by signed elementary plaquettes. There are at most \([10(n+1)]^2\) swaps; every resulting plaquette lies at distance at most \(10(n+1)\) from the root. Indeed the unsorted word has length at most \(8(n+1)+1\), and a swap changes only the two-step corner. Thus the residual equals an integer linear combination of plaquette curls with sum of absolute coefficients at most \([10(n+1)]^2\). The construction commutes with translation of the root.

Insert this decomposition on both sides of the Hessian. Gauge invariance eliminates all gradient terms. There are at most \(4(2n+3)^4\) oriented positive links in the box. Summing all root translates gives a plaquette convolution kernel \(P\) with the gauge Hessian \(d^T P d\). For each fixed color pair its complete weighted entry sum per root is bounded by

$$
6\sum_{n\ge1} n q^n[4(2n+3)^4]^2[10(n+1)]^4e^{20\sigma(n+1)}<\infty,
\qquad 0<\sigma<\tfrac1{20}\log\frac{4+m}{4}.                 \tag{3}
$$

Reanchoring the first plaquette at zero to read a convolution row costs at most the sum over all anchored plaquette pairs already in (3). The maximum offset between their bases is \(20(n+1)\). For variation directions of arbitrary norm multiply the bound by the two generator norms. The Wilson plaquette gauge action adds a local curvature Hessian to this same \(P\). Set \(Q(z)=\mathbf1_{z=0}\sum_yP(y)\), as a matrix on all six plaquette types and color indices. Both strip conditions and the equality of zero-frequency matrices in (1) now hold. The Wilson–Majorana scalar gauge Hessian, after subtraction of this full local curvature tensor, has *exactly vanishing moments of orders zero, one and two*. This argument applies in particular for \(0<m\le1/2592\). No uniform positive lower bound for the strip width in (3) follows as \(m\downarrow0\).

## Fixed gauge-invariant source insertions

The same moment conclusion applies coefficient by coefficient to the translated flat-background Hessian of any fixed finite-support gauge-invariant insertion polynomial in the Majorana fields whose compact-link coefficients have two bounded derivatives in the actual link variables. Finite Wilson words satisfy this condition. The expectation is the normalized conditional Majorana integral. For a product with \(2k\) fermionic entries retain every Wick pairing with its Grassmann sign, charge form and original spin/color contractions. Each propagator is the series

$$
D_W(m)^{-1} C^{-1}=\frac{1}{4+m}\sum_{j\ge0}q^j V^j C^{-1}.
$$

At total hopping degree \(n\), for \(k\ge1\) there are \(\binom{n+k-1}{k-1}\) ordered degrees per pairing. At each such degree the kernel is supported within distance \(n\) of the insertion support. Each product and its first two derivatives have a bound by a fixed polynomial in \(n\), since all intervening operators have norm at most one and the insertion coefficients and their first two link derivatives have the stated bounds. The bound contains the finite spin/color tensors, \((4+m)^{-k}\), and the number of Wick pairings. Every Taylor coefficient in \(q\) is gauge invariant: the powers of the covariant hopping matrix transform at their endpoints and all endpoints contract in the original invariant insertion. Its link derivative at trivial links therefore vanishes and its Hessian kills gradients. For complex insertions apply (1) separately to real and imaginary parts. For a fixed bounded support of radius \(R\), the preceding tree filling replaces \(n+1\) by \(n+R+1\); multiplication by any fixed polynomial in \(n\) preserves convergence under (3). Sum over translations of the entire fixed insertion pattern to obtain the plaquette convolution row as above. Products of fixed patterns and the finite set-partition combinations giving their conditional connected source coefficients obey the same argument. The constant is allowed to depend on the prescribed insertions, degree, and relative positions. This statement precedes compact gauge integration.

## The lifted first block through zero mass

Here keep the original first blocking measure before integrating the fine gauge field. The full fine Majorana matrix is \(L=D_W+Q^\dagger Q\), with the 81-site forest average \(Q\). The existing complex chart bounds use \(M=2592\), \(\rho=1/(4096M)\), \(c=1/(2M)\), \(H=10\), \(\lambda=2H^2/c\), and give

$$
\|I-L/\lambda\|\le q_{\rm lift}=\sqrt{1-c^2/(4H^2)}<1,
\qquad |m|\le1/2592 .
$$

This estimate holds on the common complex \(\rho\)-polydisk of every real compact configuration. The matrix has fine range sixteen, with the same bound on its gauge dependence. [Full lifted matrix, equations (1)–(8)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ba08d49c2c271126511cdea26f640480ad56430b/n1/research/stage40_followup_20261124/compact/global_compact_inverse_logarithm.md)

Use the prescribed cells. For a coarse gauge field, give a positive fine link from \(3y+u\), \(u_\alpha\in\{0,1,2\}\), the identity unless it crosses a cell boundary; in the latter case give it the corresponding coarse link \(U_\mu(y)\). This is evaluation of the existing lifted functional on specified test fields. A gauge transformation on the coarse sites pulls back to a transformation constant in each cell. Each fine Wilson path maps to a coarse path, with internal steps collapsed. This map commutes with translation by a whole cell. At the linear level the fine curl of a pulled-back link field is the pulled-back coarse plaquette curl: a \(\mu\nu\) face collapses unless \(u_\mu=u_\nu=2\); at that corner the ordinary coarse coboundary occurs. The boundary links are shared by all parallel crossings on a face, so no independent-cell gauge integral is introduced.

Group the 81 diagonal site traces of \((I-L/\lambda)^n\) in each cell. The gauge-dependent scalar action of this full lifted Majorana factor is their sum with weight \(1/(2n)\). The cell root is gauge invariant and coarse translation covariant. The homogeneous complex-polydisk bound on its complete trace is \(81\cdot12 q_{\rm lift}^n\), also when every crossing in a face has the same coarse link argument. Cauchy's inequality gives a bound \(2\cdot81\cdot12(2/\rho)^2q_{\rm lift}^n\) per pair of unit coordinate derivatives about the trivial field. Coincident derivatives and all Pauli color coordinates are included. The range from a cell root in coarse coordinate units is at most \(16(n+1)\) in each direction. Therefore the coordinate-tree proof above supplies a coarse plaquette kernel whose strip norm is bounded by a constant times

$$
\sum_{n\ge1}\frac{[1+16(n+1)]^{12}}{n}
                 q_{\rm lift}^n e^{320\sigma(n+1)+20\sigma}<\infty,
\qquad 0<\sigma<-\frac{\log q_{\rm lift}}{320}.
$$

Indeed the two link counts and the two filling area bounds cost at most the twelfth power; the offset bound is \(20[16(n+1)+1]\). All constants are uniform throughout the *closed* indicated mass interval. Subtract the zero-frequency plaquette matrix as above and apply (1) on the coarse cover. The lifted Pfaffian hence has the three exact moment cancellations in these coarse gauge probes, including at \(m=0\). The unlifted critical-mass Pfaffian and the remaining retained/source factors in the physical measure are separate quantities. At finite thermal periods the same trace cutoff argument retains the winding contributions until the cover limit.

## Exact coefficients

In the hopping normalization the spin product on an elementary positively oriented plaquette in directions \(\mu\ne\nu\) has trace

$$
\operatorname{tr}\big[(1-\gamma_\mu)(1-\gamma_\nu)
               (1+\gamma_\mu)(1+\gamma_\nu)\big]=-8.
$$

The eight rooted orientations of an unoriented plaquette and the Majorana factor \(1/(2\cdot4)\) in (2) give \(-8\kappa^4\operatorname{tr}_{\rm adj}U_p\), up to its field-independent subtraction. In a Cartan probe with adjoint eigenvalues \(1,e^{i\theta},e^{-i\theta}\), the quadratic curvature Hessian at order \(\kappa^4\) is \(16\) per plane. The exact six-step coefficient is \(1280\) per plane. For either order, if a closed path has oriented areas \(A_p\) in the six coordinate planes, its contribution to the Hessian entry \((p,q)\) in the coefficient of \(\kappa^n\) is \(-\operatorname{tr}_{\rm spin}(\prod(1\mp\gamma))A_pA_q/n\), since the second derivative of the adjoint character is \(-2 A_p A_q\). The replay sums all 168 four-step and 5,120 six-step closed walks on the four-dimensional cover; all 30 ordered off-diagonal curvature entries vanish at each order.

The October theorem is Lean source. The Wilson–Majorana application above is an analytic derivation with a separate finite replay. The gauge-integrated susceptibility additionally contains the covariance of the first variations under the interacting compact law. The positive-mass conditional Hessian and its fixed insertion coefficients do not supply that covariance, the interacting critical-mass trajectory, or bounds uniform in the number of insertions.
