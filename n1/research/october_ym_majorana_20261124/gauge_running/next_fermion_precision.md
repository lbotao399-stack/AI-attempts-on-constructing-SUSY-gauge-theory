# The physical next lifted Majorana quadratic and the conditioned second gauge density

Use two normalized side-three blocks at coupling $g$, ordinary thermal spin structure, $|m|\le1/2592$, and the two nested forest frames from [the physical history](../actual_later/two_physical_blocks.md). Fix a terminal $V$ of sufficiently small plaquette curvature with unrestricted holonomies. Let $U_1=E(V)\exp(i w_1\cdot\sigma/2)$ be the intermediate gauge field on nonforest links in a fixed small real ball. Set original fermion sources to zero and retain every incoming and outgoing Majorana coordinate. Write $T=1+\log(1/g)$. All bounds are uniform in the periodic volumes.

## The complete first-output quadratic is a valid lifted reference

The first-block forest coisometry $Q_1$ and its successor $Q_2$ are constant in these frames; their thermal lifts are kept. Write $Q_{(2)}=Q_2Q_1$. Let $U_{\rm cl}(U_1)$ be the fine stationary center of the original first tree action and $D=D_W(U_{\rm cl}(U_1),m)$ the fine Wilson matrix there. At the double staircase, the [side-nine Neumann estimate](../actual_later/two_physical_blocks.md) gives
$$
 \operatorname{Re}(D+Q_{(2)}^\dagger Q_{(2)}/4)
 \ge\big[\min\{1/4,2\sin^2(\pi/18)\}-1/2592\big] I .
$$
Here $\operatorname{Re}M=(M+M^\dagger)/2$. The finite Wilson stencil changes in operator norm by at most $C(\delta+\|w_1\|_\infty)$ upon moving from the double staircase to the center, since its fine center displacement is bounded by this same quantity for the chosen final curvature bound $\delta$. Thus on a fixed small tube the last real part is at least $\gamma I$, with $\gamma>0$ independent of the volume and $m$. The matrix $L_1=D+Q_1^\dagger Q_1$ then has real part at least $\gamma I$ as well.

For spin-color lattice vectors $x_0,x_1$ on the two earlier levels, the real part of the full lifted precision form at zero terminal spinor equals
$$
 \operatorname{Re}\langle x_0,Dx_0\rangle
   +3\|x_1-Q_1 x_0/\sqrt3\|^2+\|Q_2 x_1\|^2 .
$$
Set $J=3I+Q_2^\dagger Q_2$. Its spectrum lies in $\{3,4\}$. Square completion in $x_1$ writes the same expression as
$$
 \operatorname{Re}\langle x_0,(D+Q_{(2)}^\dagger Q_{(2)}/4)x_0\rangle
   +\|J^{1/2}(x_1-\sqrt3 J^{-1}Q_1x_0)\|^2 .
$$
Indeed $I-3J^{-1}=Q_2^\dagger Q_2/4$. Since $\|\sqrt3J^{-1}Q_1\|\le1/\sqrt3$, this bounds the joint squared norm below by coefficient $\gamma'=\min\{3\gamma/5,3/2\}>0$, using $\|x_0\|^2+\|x_1\|^2\le(5/3)\|x_0\|^2+2\|x_1-\sqrt3J^{-1}Q_1x_0\|^2$. In the original joint operator choose $x_0=\sqrt3 L_1^{-1}Q_1^\dagger x_1$ so that its fine row vanishes. The remaining row gives
$$
 \operatorname{Re}\big[3I-3Q_1 L_1^{-1}Q_1^\dagger+Q_2^\dagger Q_2\big]\ge\gamma' I .
 \tag{1}
$$
This elimination uses the full complex Wilson matrix.

Write the actual first-block log-density quadratic in the retained spinor $\chi_1$ as $-\chi_1^TC D_{\rm out}\chi_1/2$, with $C D_{\rm out}$ skew in the original Majorana coordinates. Polynomial coefficient extraction from [the complete compact integral, (4) and (6)](../stationary_response/one_loop_response.md) gives
$$
 \|D_{\rm out}-(3I-3Q_1L_1^{-1}Q_1^\dagger)\|_{b/C,1}
        \le CgT^d,\qquad
 \operatorname{Re}(D_{\rm out}+Q_2^\dagger Q_2)\ge(\gamma'/2)I .
 \tag{2}
$$
Here $b^{-1}\le CT^8$ and the norm is the weighted maximum absolute row and column sum from [the gauge bound (7)](integrated_kinetic_bound.md). The two spinor endpoints belong to the true support, and the bounded fixed charge matrix changes only the numerical constant. All first-output terms of retained degree at least four together have rooted coefficient norm at most $CgT^d$ at retained radius two. The same bound holds for their first and second intermediate gauge derivatives, since the full remainder has those bounds degree by degree in its absolute algebra.

The reference inverse in (1) is the $11$ block of the inverse of the finite-range joint two-level matrix. Its real coercivity and uniform finite-range row bound imply fixed exponential summability by real spatial exponential conjugation, also on periodic tori. Neumann inversion of the perturbation in (2) gives a full inverse for $D_{\rm out}+Q_2^\dagger Q_2$ and bounds its difference from the inverse reference by $CgT^d$ in the same weighted row and column norm. These statements concern the actual input quadratic and complete higher Grassmann degrees on this curved conditional tube.

## Gauge law with the intermediate Majorana integral performed

There is a second scalar Hessian to check when the intermediate Majorana field is integrated with its actual outgoing kernel. Denote the gauge-dependent density before the second gauge transition by $\widetilde\rho(U_1,\chi_2)$, including this intermediate spinor integration, with terminal spinor $\chi_2$ retained. At fixed $U_1$ the exact [two-kernel identity](../wilson/intrinsic/iterated_cycle_body.md) puts the finest spinor precision at $D_W(U_0,m)+Q_{(2)}^\dagger Q_{(2)}/4$, with contact $c_2=4/9$ and mean $Q_{(2)}\lambda_0/3$ before the original finest spinor is integrated. The original complete first gauge fiber remains to be integrated. In particular the lifted Pfaffian at an individual rough $U_0$ may vanish.

At the tree stationary fine field put $L_2=D+Q_{(2)}^\dagger Q_{(2)}/4$, and let $H_{\rm cl}$ and $a_e$ be the first tree Hessian and path-mean norm at the same field. Write $V_i$ for the number of sites at level $i$ in the scalar multiplicities below and $K_0=e^{4/g^2}/Z(4/g^2)$ for the exact outgoing gauge constant. The [one-step gauge saddle](../stationary_response/one_loop_response.md), with the twice-lifted finest Gaussian, gives on the fixed real tube
$$
\begin{aligned}
 \log\widetilde\rho(U_1,\chi_2)={}&
 V_1\log\!\left[K_0^4\left(\frac{g^3}{16\pi^2}\right)^{244}(2\pi)^{366}\right]
       +6V_2\log c_2
       - g^{-2}\mathcal S_{\rm cl}(U_{\rm cl};U_1)
       +\tfrac32\sum_{\substack{e\\\mathrm{first\ output\ edges}}}\log a_e \\
 &-\tfrac12\operatorname{Tr}\log H_{\rm cl}
      +\tfrac12\operatorname{Tr}\operatorname{Log} L_2
      -\tfrac12\chi_2^TC\left[c_2^{-1}I-
          (9c_2^2)^{-1}Q_{(2)}L_2^{-1}Q_{(2)}^\dagger\right]\chi_2
       +\widetilde{\mathcal E}_g .
 \tag{3}
\end{aligned}
$$
For $h=0,1,2$ the absolute rooted sum of $h$ intermediate gauge derivatives of $\widetilde{\mathcal E}_g$ is at most $CgT^d$ at retained radius two and support exponent $b$ with $b^{-1}\le CT^8$, after possible changes of fixed constants.

To verify (3) after the exact change of fermion precision, use the same finite center $U_k$ of the actual first conditional gauge action as in the one-step saddle. At the double staircase the twice-lifted Wilson matrix has uniform positive real part and bounded norm. Thus $\|I-L/\Lambda\|<q<1$ for sufficiently large fixed $\Lambda$ on a fixed smaller complex tube, by expanding its squared norm. The matrix has fixed finite range in the terminal-cell units. A fixed grouped power has complete row, column and support-root cost bounded by $CM^8q^M$ before assigning positive support and coefficient radii; each endpoint and each root has at most polynomially many neighboring entries within the ball of the fixed power. Choose $M$ to make this bound small, then its positive support exponent and real-center Taylor radius sufficiently small to keep the bound below $1/2$. This gives fixed true-support norms for the inverse and absolute log by the same grouped inverse integral as in [the gauge kinetic proof](integrated_kinetic_bound.md). The perturbation from the double staircase to $E(U_1)$ is small in this algebra by the fixed stencil, the weak $w_1$ tube, and the perturbation to $U_k$ is small by the linked center contraction. This supplies the frozen inverse, oriented Pfaffian, and all shifted-mean attachments at uniform positive exponents and radii, including the shift $(3c_2)^{-1}L^{-1}Q_{(2)}^\dagger\chi_2$. For the estimates involving an exactly finite reconstruction one may instead enclose the $O(T)$ dependence in balls as in the two-block construction; the resulting complete covariance and shift attachment cost is at most a polynomial in $T$.

The only unfrozen fermionic term is the full hopping compensator $-\lambda_0^TC[D_W(U_0)-D_W(U_k)]\lambda_0/2$. Use the [joined Wick estimate (1)–(2)](../wilson/later_collars/joined_fermion_collars.md). For its attachment budget $H$, a nearest-neighbor term costs at most $C H^2 g r$ on its good input neighborhood and $C H^2$ on unrestricted real input. The finite reference map enlarges the neighborhood and its incidence by $v\le CT^4$. Assign each term intersecting the bad set to the collar of its connected component using the complete stencil. Charge its exponential $\exp(C H^2v|\Gamma|)$ to that integrated collar, exactly as for (5) of [the two-block proof](../actual_later/two_physical_blocks.md). All covariance attachments and matchings, including those between distinct initial collars, remain in the joined sum. Coarse analytic perturbations at a fixed $U_1$ preserve these bounds at the good and bad radii $c/v^2$ and $c g^2/v^2$ from [the one-step derivative estimate](../stationary_response/one_loop_response.md). In the hopping difference this follows by telescoping its two controlled complex link matrices, around the same varying center, on the good ray; the unrestricted difference is bounded by their sum. The attachments at these smaller radii fit the positive coefficient norm just proved. The original gauge and Haar factors are unchanged. Projection to this two-level forest chart restricts variations of the intermediate link variables and entails only fixed coordinate and support multiplicities.

Use the [first physical gauge collar budget](../compact_whitening/budget.md), counting all $81$ first-cell roots of one terminal cell with fixed multiplicity. Increase its cutoff $r^2$ by the collar cost just given times the collar size per bad center, multiplied by $2/a_*$ for the radial Gaussian decay exponent $a_*$, and by $(16/a_*)\log(1/g)$. The total cutoff squared remains bounded by a fixed polynomial in $T$. The resulting rough activity can carry a mark of radius $g^{-8}$ and still obey the elementary bound $b/64$ after the fixed multiplicity and Wick attachment factors (increase its additive constant if necessary). The restricted all-good costs are at most $CgT^d$ by the good compensator bound, the polynomial cutoff and the gauge good/tail estimates with truncation order $N=\lceil AT\rceil$ for sufficiently large fixed $A$. The absolute marked tree sums therefore give $CgT^d$ for the all-good log at $c/v^2$ and $C b g^8$ for the difference from the complete log at $c g^2/v^2$. Their first $h\le2$ derivatives cost at most $h!$ times the inverse radius to power $h$, which proves the claimed $CgT^d$ remainder. In the external frozen determinants and the shifted terminal quadratic replace $U_k$ by the tree center using the inverse homotopy in their fixed positive tube. The center difference is bounded by $Cg^2$ in the rooted norm, and the gauge action difference uses its vanishing first fine variation as in the one-step saddle. The constants in (3) follow directly from the normalized twice-convolved Grassmann kernel and the one-layer gauge Haar/Gaussian Jacobian. The fixed positive branch of the frozen lifted determinant and the small connected relative integral determine the real scalar logarithm on the tube.

In particular define the true conditional scalar action $-g^2\log\widetilde\rho(U_1,0)+\sum_eV_{g,2,e}(V\mid U_1)$, including the original intermediate spinor contraction and the actual second normalized gauge kernels. With this action in place of $S_{\rm eff}$, [the gauge estimates (7)–(8) and stationary-center construction](integrated_kinetic_bound.md) hold verbatim: its tree action and strict joint tree gap are the same, and the three one-loop scalar terms in (3) have uniform fixed-exponent derivative norms. This gives the conditional finite-torus gauge gap after both earlier spinors and the complete finest gauge fiber have been integrated. The remaining $U_1$ gauge integral and the terminal Berezin integral define the next physical observables.
