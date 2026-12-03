# A native Haar/Berezin angular deformation for arbitrary scalar mass tests

For scalar mass sources the finite lattice angular variation closes at first order after adjoining explicit gauge-transported bond insertions. One is the derivative of a local Wilson hopping coefficient. This gives an undivided identity on the original thermal measure and a source-local norm estimate with no fine-lattice difference loss and no factor of the total volume. Its remaining *signed* response is an actual action and insertion calculation. The construction moves the orbital derivative and the internal spin action simultaneously, as in the [November QCD path argument](november_transfer.md).

## Fields and rotation

Take dimensionless $D=D_W$, $K=CD$, $D^TC=CD$, action $S=S_g+\chi^TK\chi/2$, and the original Pfaffian orientation. Write $\omega$ for the original Haar/Berezin integral divided by its nonzero unmarked value $Z$. For the plane $ij$ use $\xi_i=-x_j,\ \xi_j=x_i$, and $\Sigma=\gamma_j\gamma_i/2$. The physical test generator on scalars is $-\xi\cdot\partial$. Its dual field action has an orbital term and the onsite spin term $-\Sigma$. Before and after moving a test, use the same spin-trivialized chart and a collar covering all stencils. Extend each nonzero $\xi_\mu$ periodically as a bounded function of the transverse coordinate, agreeing with the indicated linear function wherever a test or its collar is supported. This is a finite field deformation; the orbital formula on the torus needs only this local agreement.

For unit lattice directions $e_\mu$, let $U_{xy}^{\rm adj}$ include adjoint parallel transport and the appropriate AP sign along the oriented straight path from $x$ to $y=x+ha e_\mu$. It transports a field at $y$ to $x$. Denote the resulting covariant shift by $T_\mu^h$. Choose $N_\mu>2q$ and use the real centered-derivative weights $d_h$ of [equation (8)](angular_ward.md), $1\le h\le q$. On gluinos use the even Grassmann derivation $\mathcal X\chi=A\chi$, where
\[
 A=\sum_{\mu=i,j}\frac{\xi_\mu}{a}\sum_{h=1}^q d_h(T_\mu^h-T_\mu^{-h})-\Sigma .
\]
Here $A^TC+CA=0$. The paths are real orthogonal, the two transverse multipliers commute with the corresponding shifts, and $\Sigma^TC+C\Sigma=0$. In particular $\operatorname{Tr}A=0$.

Here is one explicit gauge-covariant, Haar-divergence-free link variation for the same vector field. For the link $e=(x,\mu)$ let $P_{\nu,-\mu}(x)$ be the fundamental plaquette on the loop $+\nu,-\mu,-\nu,+\mu$ based at $x$ ($\nu\ne\mu$). Set
\[
 YU_e=V_e U_e,\qquad
 V_e=\sum_{\nu\ne\mu}\frac{\xi_\nu(x)}{a}
        \frac{P_{\nu,-\mu}(x)^{-1}-P_{\nu,-\mu}(x)}{2}.
\]
Each summand is anti-Hermitian and traceless for $SU(2)$ and transforms at $x$. The loop uses the incoming $\mu$ link at $x$ and avoids $U_e$. Thus $V_e$ is independent of the very link differentiated by its left-invariant Haar vector field, and the Haar divergence vanishes. On gauge fields $\mathcal X=Y$. The mixed dependence of $A$ on the links gives no additional term in the supertrace of the Jacobian. Consequently the unnormalized identity $\int e^{-S}\mathcal X I=\int e^{-S}(\mathcal X S)I$ holds for every polynomial insertion, including at singular Pfaffian backgrounds in the polynomial integrand. There is an integration over links in the Haar part of this identity. The explicit full score is
\[
 \mathcal X S=Y S_g+\tfrac12\chi^TC\{YD+[D,A]\}\chi . \tag{N1}
\]
The braces here group a sum. This is a change of variables before fermion elimination, with $\omega(\mathcal X S)=0$. Its use does not assume that individual rough link histories admit a physical rotation. Other compensating link variations require their correct divergence in (N1).

## Exact source transport and its physical cost

Define the mass **action** density $M_x=\chi_x^TC\chi_x/2$. A source differentiating $e^{-S}$ has the opposite sign and can absorb it in its multiplicative coefficient. For a forward path from $x$ to $y$ as above define
\[
 B_{xy}=\tfrac12\chi_x^T C U^{\rm adj}_{xy}\chi_y=B_{yx},\qquad
 G_{xy}=\frac{M_x+M_y}{2}-B_{xy}
       =\tfrac14(\chi_x-U^{\rm adj}_{xy}\chi_y)^T C(\chi_x-U^{\rm adj}_{xy}\chi_y).
 \tag{N2}
\]
Transpose, the skewness of $C$ and the odd Grassmann factors give the symmetry. For a nearest-neighbor bond $G_{xy}$ is precisely the action derivative with respect to its scalar Wilson coefficient, when that coefficient changes the hopping and its two diagonal halves together. Equivalently $\partial_{r_{xy}}D$ has diagonal blocks $I/2$ at $x,y$ and off-diagonal blocks $-U_{xy}^{\rm adj}/2,-U_{yx}^{\rm adj}/2$. For longer paths (N2) specifies the new insertion exactly.

Take any compact scalar test $F(x_1,\ldots,x_k)$, with arbitrary angular dependence, and homogeneous sources $O_t(x_t)=c_t M_{x_t}+b_t I$, e.g. $c_t=z_t a^{-3}$. Define $I_F=a^{4k}\sum_{\mathbf x}F(\mathbf x)\prod_t O_t(x_t)$. Let $L_a F=-\sum_{t,\mu}\xi_\mu(x_t)D^{(q)}_{t,\mu}F$. In the following sums $t$ ranges over the slots, $\mu=i,j$, $1\le h\le q$, $x=x_t$, $y=x+hae_\mu$, and $F_y-F_x$ denotes replacement in this one slot. For a marked bond function $P_{xy}$ put
\[
 {\cal J}(P;F)=a^{4k}\sum_{\mathbf x,t,\mu,h}
   c_t\,\frac{2d_h}{a}\,\xi_\mu(x)\,(F_y-F_x)\,
         P_{xy}\prod_{s\ne t}O_s(x_s).
\]
Then the two pre-integration identities and the normalized Ward identity are
\[
 \mathcal X I_F=-{\cal J}(B;F),\qquad
 I_{L_a F}-\mathcal X I_F=-{\cal J}(G;F),\qquad
 \boxed{\ T(L_a F)=\omega((\mathcal X S)I_F)-\omega({\cal J}(G;F))\ }. \tag{N3}
\]
Indeed $\mathcal X M_x=\chi_x^TCA\chi_x$; the spin term is zero because $C\Sigma$ is symmetric. Pair the two orientations of each differentiated path. This gives the forward difference of the test against $B_{xy}$. Ordinary periodic summation by parts gives the same forward difference against $(M_x+M_y)/2$ for the orbital term. The onsite $b_t$ has zero variation and its orbital term sums to zero because $\xi_\mu$ is constant along $\mu$. These manipulations hold for every slot, including equal sites, with the complete same-slice insertion. The corresponding integer bond algebra and periodic identities are [compiled in Lean](AngularTransport.lean). For nearest neighbors and any source $O$ independent of $r_{xy}$ before differentiating, $\omega(G_{xy}O)-\omega(G_{xy})\omega(O)=-\partial_{r_{xy}}\omega(O)$. Thus the dictionary error includes a measurable signed response to local anisotropic Wilson hopping.

For a quantitative finite-cutoff estimate choose the transfer normal outside the $ij$ plane, so every marked path lies in a single slice. In a canonical spin/coherent basis put
\[
 u_\kappa=\sqrt{2\kappa}\,4\sqrt{\max\{(1-6\kappa)^{-1},(1+6\kappa)/(4\kappa^2)\}},
 \qquad m=(2\kappa)^{-1}-4>-1 .
\]
For each canonical component the factor $\sqrt{2\kappa}$ converts the dimensionless hopping convention to $D_W$. The original local source bound is the sum of absolute gauge-coefficient sup norms times $u_\kappa^{\rm degree}$ in independent coherent variables. The site and bond Majorana forms above have coefficient sums at most $12$ and $36$, respectively: $\sum_{\alpha\beta}|C_{\alpha\beta}|\le8$ in four spin dimensions for unitary $C$, with 3 diagonal or at most 9 adjoint color entries; the factor $1/2$ is included. A basis in which the spin components use additional linear combinations can equivalently use the corresponding expanded coefficient sums. The finite gauge coefficients of the transport in a rotated quantization frame still have modulus at most one. Put $B_t=12u_\kappa^2|c_t|+|b_t|$. Combining products on tied slices first, the same estimates bound any ordered joint word by the product of its per-mark coefficient budgets. [One-slice sources and signed physical traces, equations (17)–(24)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dca73e7869c364b5a1a712f1da1ce65a6974ef6a/n1/research/stage25_20261124/source_transfer_theorem.md)

Let $r_\sigma=1$ for an AP normal. For a periodic normal use $r_\sigma=Z_{\rm A}/|Z_\sigma|$ with the same transverse seams. The parity supertrace costs at most the reference AP trace times the operator-norm product. This comparison does not divide by a possibly vanishing periodic partition function unless it is the specified nonzero physical $Z_\sigma$. For purely spatial planes one can always use the original AP time normal. For a time-space plane one can use a spatial normal; the actual all-sixteen-seam theorem bounds $r_\sigma$ by $(1+\epsilon_N)/(1-\epsilon_N)$ on its narrow signed mass window. [Spin sectors, domain and full-slice argument](harmonic_seam_transfer.md)

Set $\Lambda_q=2\sum_{h=1}^q h|d_h|$, and let $H_q$ bound both the absolute coordinates and active velocities over the support and $qa$ halo of the finite rotation path. With $M_1(F)$ the sup norm of the unit directional first partials in any one slot, define
\[
 D(F)=2H_q\Lambda_q (2H_q+a)^{4k}\,M_1(F)\,
        r_\sigma\,u_\kappa^2\sum_t|c_t|\prod_{s\ne t}B_s .
\]
For the actual signed original hierarchy, including separated nonradial $F$,
\[
 |\omega((\mathcal X S)I_F)|\le36 D(F),\qquad
 |\omega({\cal J}(G;F))|\le48 D(F). \tag{N4}
\]
The first estimate evaluates the entire integrated action response by the first identity of (N3). It avoids a volume-extensive absolute bound on the action. The second uses (N2). The lattice count over the source support is bounded by $(2H_q+a)^{4k}/a^{4k}$; the test increment costs $ha M_1(F)$, cancelling the $1/a$ of the angular displacement. These inequalities pay for point splitting at the source without an extra inverse spacing or a mean-sign bound in an AP normal. They do not make the two terms separately small at engineering normalization. In the near-negative window (N3) identifies their required *signed cancellation*. For a full source dictionary, varying explicit gauge links and non-scalar spin/mixing matrices in $I$ also contributes. The on-site cubic field already forces split-site coefficients, quantified in [the source-derivation obstruction](angular_leibniz.md). The [negative Ward-root calculation](signed_ward_root.md) uses an independent controlled comparison to pay the orbital-plus-spin residual on its specified separated source family and trajectory.
