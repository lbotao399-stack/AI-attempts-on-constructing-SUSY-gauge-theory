# The two angular coefficients of the original based-plaquette regulator

Research input [d933ca6](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/d933ca66b78e6840c08e2a54b2b129a1c92a1389), native original, C09. Use zero component angles and sum over the physical bundle sectors. The Pauli metric, cell subtraction, ordered edge product, physical sources, auxiliary positive infrared mass and subtraction momentum are those of the [compact one-loop proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d933ca66b78e6840c08e2a54b2b129a1c92a1389/n1/research/stage30_20261124/perturbative/compact_one_loop.md).

## Local gauge polarization

The original gauge action is $\|F_{\nabla'}\|^2/2+\|L_{s,U}P\|^2/2$ at one plaquette corner. It is invariant under the ordinary coordinate permutations $S_4$. For an elementary reflection with unit normal $u$ the spin lift is $\mathrm i\gamma_5\gamma(u)$ in the source convention. Odd permutations exchange the two chiralities and preserve the charge pairing and the positively oriented adjoint Majorana integral. [Coordinate group](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d933ca66b78e6840c08e2a54b2b129a1c92a1389/n1/plaquette_rotations.md) · [Chirality exchange, §8](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d933ca66b78e6840c08e2a54b2b129a1c92a1389/n1/position_space_index.md)

Write $H_{\mu\nu}(p)$ for a homogeneous term of the local gauge-background polarization with momentum $p$ in the orthonormal four-axis frame. The Pauli metric is the unique invariant color pairing. In midpoint coordinates the Ward multiplier is $2\sin(p_\mu/2)$ up to a common factor of $\mathrm i$. Its leading term forces the constant polarization to vanish. Its next term is cubic, so the homogeneous kernels of degrees one and two separately obey $p^\mu H_{\mu\nu}=0$. Interchange gives $H_{\mu\nu}(p)=H_{\nu\mu}(-p)$. Thus the degree-one tensor multiplying $p^\rho$ is antisymmetric in the first two slots and in the first and third slots. A permutation of two occupied coordinate directions negates its corresponding three-form entry. Hence the invariant degree-one kernel vanishes.

At degree two $\partial_\mu$ denotes differentiation in $p^\mu$. The symmetric transverse homogeneous polarization satisfies

$$
\begin{split}
6H_{\mu\nu}
=p^\rho p^\sigma\big[
&\partial_\rho\partial_\sigma H_{\mu\nu}
-\partial_\mu\partial_\sigma H_{\rho\nu}\\
&-\partial_\rho\partial_\nu H_{\mu\sigma}
+\partial_\mu\partial_\nu H_{\rho\sigma}\big].
\end{split}
$$

Euler differentiation and two derivatives of transversality give the four contributions $2H,H,H,2H$. The bracket is a symmetric form on two alternating index pairs. For $n=(1,1,1,1)$ its two-form space decomposes into $n^\flat\wedge W^*$ and $\Lambda^2W^*$, with $W=n^\perp$ in the Euclidean metric and $\flat$ denoting metric duality. These are the inequivalent irreducible representations $W$ and $W\otimes\mathrm{sgn}$, where $\mathrm{sgn}$ is the permutation sign. Both are absolutely irreducible. Thus the two gauge quadratic forms are $\|F\|^2$ and $\|\iota_nF\|^2$, where $\iota_n$ contracts the first curvature slot. For project vectors $w=(1,-1,0,0)$ and $z=(0,0,1,-1)$ the corresponding curvature tests give

$$
\begin{array}{c|rr}
F & \|F\|^2 & \|\iota_n F\|^2\\ \hline
w^\flat\wedge n^\flat &8&32\\
w^\flat\wedge z^\flat &4&0 .
\end{array}
$$

The probes separate both coefficients. [Cartan tests, §6](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d933ca66b78e6840c08e2a54b2b129a1c92a1389/n1/supercurrent_channels.md)

Subtract their non-Abelian curvature completions. The remaining cubic local vertex of dimension at most four has momentum degree at most one. Its vanishing quadratic term makes it separately transverse in the first and second legs. Expanding at zero first momentum forces every nonzero monomial to depend on that momentum. The same holds for the independently variable second momentum. Each monomial would have degree at least two. The remaining quartic vertex is constant in momenta and transverse, hence zero. A local Chern–Simons three-form coupled to a constant direction already has the excluded alternating three-tensor in its quadratic jet. The separate degree-four sector term $\int\operatorname{tr}F\wedge F$ changes sign under odd permutations. The positively oriented microscopic theory has $\theta=0$. A continuous perturbative correction cannot jump to the other parity-fixed value $\theta=\pi$. Nonlocal winding responses are retained as infrared terms.

## Physical gluino bilinears

For the Majorana charge pairing $C$ and a Clifford product $\Gamma$ of exterior degree $r$, $(C\Gamma)^T=-(-1)^{r(r+1)/2}C\Gamma$. At zero derivatives the bilinear needs antisymmetric $C\Gamma$, giving ranks $0,3,4$. Ranks 3 and 4 have no $S_4$ invariant, and the scalar mass changes sign under the physical axial generator $\lambda\mapsto\mathrm i\gamma_5\lambda$. With one derivative, integration by parts requires symmetric $C\Gamma$, giving ranks $1,2$. Rank 2 commutes with $\gamma_5$ and changes sign in the bilinear. Rank 1 anticommutes with $\gamma_5$. The two vector summands $\mathbb R n,W$ therefore allow the usual kinetic form and $\lambda^TC\gamma(n)\nabla_n\lambda$, with the Pauli pairing understood. After covariantizing each, any remaining one-gauge two-gluino vertex at dimension four would be momentum-independent and transverse in its gauge leg, hence zero. Fermion parity excludes odd counts, four gluinos have dimension six, and a lone adjoint curvature has zero trace. The vacuum term completes the list. The nonzero scalar term of the blocked spinor remains subject to the blocked axial identity with all higher-fermion and source terms.

## One-loop logarithm

On the fine lattice at the vacuum, the full one-loop gluino two-point correction is also equal for the original and four-corner actions in the same hypercubic background gauge. In the one-loop Hessian at zero background gauge field and arbitrary background gluino, the pure-gauge contribution is exactly the common vacuum Hessian. The gauge–gluino mixed blocks, fermion block, and two-gluon contact of the gluino bilinear all come from the identical fermion action. Thus the graded Gaussian determinant has identical quadratic gluino coefficient on both routes. Equivalently the two one-gluon vertices and the two-gluon tadpole use the same propagators and vertices. A reducible graph through a pure-gauge one-point tadpole vanishes since a single adjoint color has no invariant vector. Hypercubic symmetry of the four-corner two-point function makes the additional anisotropic coefficient zero at this order, including its local finite part, for the physical fine field in this gauge. The second kinetic parameter remains allowed by the original action's exact group.

At the vacuum the original and four-corner Hessians coincide, since linearized corner curls are signed translates and the free scalar convolution commutes with translations. The gauge-fixed inverse bound and ghost zero set are therefore exactly those of §2 of the compact one-loop proof. For the actual original cubic and quartic gauge vertices, the contour reconstruction and finite paths are analytic at the identity. Each fixed derivative of a covariant convolution costs a polynomial in path length, absorbed by exponential kernel decay. For independently polarized smooth connections, complexify the finitely many amplitude parameters on a small polydisc. The reconstruction contour stays separated, and the complex-transport exponential growth stays below the fixed kernel decay rate. The $a^2$ error of the original sampled-action proof retains its bound on a smaller polydisc. Cauchy differentiation therefore gives the full continuum Yang–Mills vertices with local errors bounded by a constant times the third, second and first powers of the sum of momentum norms, at quadratic, cubic and quartic order respectively. The compact proof's polarization argument precedes its corner average, so these estimates hold for the original sampled action itself. [Original sampling proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d933ca66b78e6840c08e2a54b2b129a1c92a1389/n1/smooth_gauge_force.md)

Subtract the zero constant and linear integrated Taylor jets of the infinite-volume two-point amplitude after combining gauge, ghost, Haar and constraint contributions. Each projected order-two Taylor term has logarithmic lattice degree zero. The smooth periodic symbols, absence of additional poles, correct continuum limits and common positive infrared masses verify the one-loop integral hypotheses separately for both angular projections. At fixed physical volume the compact proof bounds the physical winding corrections by a summable inverse fifth power after five momentum derivatives. Changing the auxiliary squared mass adds an extra resolvent and leaves the logarithmic coefficient fixed. The gauge-plus-ghost and full cell-subtracted adjoint Majorana contributions to the coefficient of $S_{\rm YM}=\|F\|^2/2$ in either channel give

$$
\left(-\frac{22}{3}+\frac43\right)\frac{1}{(4\pi)^2}
\log\frac1{a^2\mu^2}
=-\frac6{(4\pi)^2}\log\frac1{a^2\mu^2}.
$$

Their angular difference has zero logarithm. Subtract from each projected integral the displayed logarithm and its continuum infrared response in the same finite-volume prescription. Its finite $a\downarrow0$ limit defines that channel's matching constant. Finiteness follows from the finite part of the same theorem. [Adams and Lee](https://arxiv.org/abs/0709.0781) · [Normalizations and heat traces](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d933ca66b78e6840c08e2a54b2b129a1c92a1389/n1/joint_one_loop.md)

## Physical compact fiber

On the actual ordered-edge Haar fiber the original action has a unique vacuum minimum and a gapped constrained Hessian by its own global coercivity. Compactness off an interior vacuum neighborhood, the admissibility margin and the implicit-function theorem give an interior unique minimum $u_*(v)$ at fixed finite volume and sufficiently small prescribed coarse links $v$. The fixed-volume Laplace proof applies with this original stationary point and Hessian. Its full source-polynomial amplitude includes the Haar factor $J_{\rm Haar}$ and lifted Majorana factor $\mathcal W(L_f)$. Their source-independent one-loop contribution to the coarse action is

$$
\tfrac12\log\det H_{\rm fiber}(v)-\log J_{\rm Haar}(u_*)-\log\mathcal W(L_f(u_*,v)).
$$

At stationary coarse background, Gaussian Schur elimination and multiplication by the retained Majorana Pfaffian reconstruct the unsplit gauge and fermion one-loop terms, with their original Haar and heat normalizations. The auxiliary pin, if used in a loop, transforms with the full quadratic form. The actual fine fiber is already gapped and its fixed-order coefficients are continuous as the pin is removed. The forest is a coordinate choice. The three-link map commutes with all ordinary axis permutations, so the stationary coarse action inherits $S_4$.

The inverse constrained Hessian decays exponentially by the gap. Finite implicit differentiation of the stationary equations gives smooth local higher vertices at the vacuum. The zero-alias coarse gauge propagator has transverse residue $3^{-4}3^2(9/p^2)=1/p^2$ and all nonzero aliases are analytic at zero. Only this principal residue of the zero alias enters the logarithm. This fixes the common principal Maxwell normalization in the two angular channels. Gauge covariance and the cubic and quartic uniqueness proven above fix its principal higher vertices. The retained spinor also has unit Dirac residue from its exact free covariance. Its leading one-gluon vertex is fixed by its covariant Dirac linearization, since a remaining transverse momentum-independent gauge vertex must vanish. Its higher derivatives are smooth by the gapped inverse. The remaining coarse gauge, ghost and Majorana integrals therefore obey the same projected logarithmic theorem. [Original fiber coercivity](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d933ca66b78e6840c08e2a54b2b129a1c92a1389/n1/vacuum_gauge_integral.md) · [Laplace and Schur proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d933ca66b78e6840c08e2a54b2b129a1c92a1389/n1/research/stage30_20261124/perturbative/compact_fiber_laplace.md)

For each probe, the change in its normalized local gauge coefficient in the first step is $-6(4\pi)^{-2}\log9$ plus its native finite matching constant minus its coarse finite matching constant. In the first angular probe divide by its Maxwell response $8$, and in the second divide by $4$. Each normalized probe has its own fine and coarse finite matching constants. The independent anisotropic coupling has zero logarithm. Their numerical values and possible accidental equalities are undetermined here. This result concerns the physical perturbative C09 coefficient. The multiscale nonperturbative remainder and supersymmetry quantum master equation remain open.
