# Local spin profiles, translation contacts and the rigid restriction

The global ghost of [BV](bv.md) is a useful restriction, but it hides terms supported on links between different profiles. We give the full local version on the same Haar/Berezin density, including the SQCD columns. All formulas are for formal source variables. They define Ward tests, with no new gauge symmetry assumed.

## 1. The lift

Use independent commuting spinors $z_x$ of ghost number one in the chosen spin lift, and independent odd $\tau_x^\nu$ of ghost number one with periodic continuation. Keep the gauge ghosts and all canonical antifields. Set
$$
 v_x^\nu=z_x^TC\gamma_\nu z_x,\qquad
 s\tau_x^\nu=2v_x^\nu,\qquad s z_x=0,\qquad sc=c^2 .
$$
Use [BV (4)](bv.md#2-one-rigid-source-with-the-correct-seam) and [Matter (2), section 4](matter_bv.md#4-pullback-to-the-interacting-lattice) for $Q_z$. Define $P_\tau=\sum_{x,\nu}\tau_x^\nu P_{\nu,x}$ by
$$
 \begin{aligned}
 P_\tau U_{xy}
  &=\tfrac12\sum_\nu
     (\tau_x^\nu F_{\nu\mu}(x)U_{xy}
                   +\tau_y^\nu U_{xy}F_{\nu\mu}(y)),\qquad y=x+\hat\mu,\\
 P_\tau f_x&=\sum_\nu\tau_x^\nu(\nabla_\nu^c f)_x
                      \qquad(f=\lambda,\psi,u_\pm),\qquad
 P_\tau X_\eta=0.
 \end{aligned}                                                               \tag{1}
$$
The field part is $s_g+Q_z+P_\tau$. All new ghosts are inert under gauge transformations. Put $H_1=\sum_i(-1)^{p_i}q_i^*s q^i$ and, writing $\theta_{\eta,x}$ for the commuting spinor antifields, set
$$
 H_2=\tfrac12\sum_{\eta,x}\theta_{\eta,x}^T M_{\eta,x}\theta_{\eta,x},\qquad
 M_{\lambda,x}=4(\Gamma z_x)(\Gamma z_x)^T,\qquad
 M_{\psi,x}=-8(z_{x,+}z_{x,-}^T+z_{x,-}z_{x,+}^T).
$$
Use identity on color and flavor. As before $X_\eta$ is the independent algebraic spinor and $H=H_1+H_2$. This local lift reduces literally to the rigid field table at constant ghost values on the fundamental box. The signs on spin continuations are necessary even for the constant-box restriction.

## 2. Two extra terms

The translation part now has a gauge divergence. Let $D_{\nu,x}=\operatorname{div}_\mu P_{\nu,x}$ for the reference measure. With $C_L=\sum_a dL(T_a)^2$, let $V_{r,\nu\mu}$ be the positively oriented plaquette with steps $+\nu,+\mu,-\nu,-\mu$ from $r$ in representation $L$. Then
$$
 \begin{aligned}
 \sum_{x,\nu}\tau_x^\nu D_{\nu,x}
   =-\tfrac14\sum_{r,\nu,\mu\ne\nu}
     &\operatorname{Re}\operatorname{tr}_L(C_L V_{r,\nu\mu})\\
     &{}\times(\tau_{r+\nu}^\nu+\tau_{r+\nu+\mu}^\nu
                       -\tau_r^\nu-\tau_{r+\mu}^\nu).
 \end{aligned}                                                               \tag{2}
$$
The notation under the sum means all $r$, all $\nu$ and all $\mu\ne\nu$. To check, the clover component of a leaf in direction $a$ is $-\operatorname{Re}\operatorname{tr}_L(dL(T_a)V)/2$. At a vertex of the plaquette the $\mu$ edge is first or last in the cyclic leaf. Differentiation on that endpoint inserts $dL(T_a)$ with the traversal sign. The coefficient $1/2$ in (1) leaves $-1/4$. The Casimir insertion is central in this representation, including under a disconnected group action, so all four traces agree. The two endpoints on the positive $\mu$ edge have positive traversal and the other two negative. The central matter and gluino differences have no diagonal entries. This proves (2), also for side two. The $Q_z$ divergence is zero for every profile since each diagonal derivative is zero or a link-invariant rotation.

For the second term write $N_{\eta,\nu;xy}$ for the spin-blind block of the signed covariant central difference from $y$ to $x$. Thus $N_{yx}=-N_{xy}^T$ in real frames. Then
$$
 \begin{aligned}
 B_2=(H_1,H_2)
 =-\tfrac12\sum_{\eta,\nu,x,y}\theta_{\eta,x}^T N_{\eta,\nu;xy}
           \big(\tau_x^\nu M_{\eta,y}-\tau_y^\nu M_{\eta,x}\big)
                                                         \theta_{\eta,y}.
 \end{aligned}                                                               \tag{3}
$$
In fact $(H_1,\theta_{\eta,y})=-\partial^L_{\eta_y}H_1$. The derivative of $-\theta_{\eta,x}^T\tau_x^\nu N_{xy}\eta_y$ passes the odd $\tau$ and gives a plus before this overall minus. Contract with $M_{\eta,y}\theta_{\eta,y}$, exchange endpoints and average. No link or scalar variation of $M$ occurs. Gauge terms cancel by invariance, and differentiating the $Q$ shifts of the even fields gives zero after contraction with $M$ by [BV (8)](bv.md#3-the-quadratic-antifield-is-fixed-by-the-full-spin-symbol) and $z_x^T C P_\sigma M_{\psi,x}=0$. All other $Q$ shifts of fields are independent of the spinors. This proves (3) and $\Delta H_2=(H_2,H_2)=0$.

In particular an arbitrary local translation profile can produce a quadratic-antifield term even at constant $M$. Taking a constant translation alone does not cancel it if $M$ varies. Both (2) and (3) vanish under the rigid restriction.


## 3. Weighted identity and consistency

Let $\rho$ be the original physical density with either pure or vectorlike matter and let $P_v=\sum_{x,\nu}v_x^\nu P_{\nu,x}$. Use $A,B$ as composite indices $(x,\nu)$ in sums. The exact answer in local ghost coordinates is
$$
 \begin{aligned}
 s^2 f&=(Q_z^2+2P_v)f+\sum_A\tau_A[P_A,Q_z]f
                          +\tfrac12\sum_{A,B}\tau_A\tau_B[P_A,P_B]f,\\
 \mathscr M_\rho&=e^{-H}\Delta(\rho e^H)\\
   &=W_Q+\sum_A \tau_A W_A-\sum_i q_i^*\rho\,s^2q^i
       -\sum_{\eta,x}\theta_{\eta,x}^T M_{\eta,x}\partial^L_{\eta_x}\rho
       +B_2\rho,\\
 W_Q&=Q_z\rho,\qquad W_A=P_A\rho+D_A\rho,\qquad
                                 \Delta(e^H\mathscr M_\rho)=0 .
 \end{aligned}                                                               \tag{4}
$$
The square is on the physical fields, with zero on the ghosts. Equivariance cancels the mixed gauge terms. The local $2P_v$ comes exactly from differentiating $\tau_A$ in the lift. These facts and (2)–(3) give (4) by the second-order product identity. In the pure case $W_Q$ is the local profile [BV (11)](bv.md#linear-source-and-scalar-row) and in the coupled case use [Matter (7)](matter_bv.md#4-pullback-to-the-interacting-lattice). At $\tau=0$ the link and spinor rows in BV (12) and Matter (8) still hold with sitewise $z,v,M$ and with the following order of operations.

* In $QF$, use the actual two endpoints of each varied link. In the matter difference $\nabla_\mu^c(Q u_\sigma)$ the ghost stays at the shifted site.
* In $2v^\nu\nabla_\nu^c$, use the value $v_x$ at the output site. In the link variation use the value at each endpoint as in (1). Thus $Q_z\ell_{x\mu}$ cancels exactly the corresponding endpoint of $2P_v$, and the nonabelian term $\frac{g^2}4(U\ell_y^2-\ell_x^2 U)$ remains.
* In the equation row $M_{\eta,x}$ multiplies the derivative of the **full** density at $x$. Differentiating the principal spinor coordinates through the summed columns in the Yukawa term remains necessary.

A useful identity before integration follows by taking the two-spin coefficient at zero translation and gauge ghosts. Define the even weighted vector $R$ by the components
$$
      R^i=\rho(Q_z^2+2P_v)q^i+
     \begin{cases}
          (M_{\eta,x}\partial^L_{\eta_x}\rho)^i,&q^i\text{ in }\eta_x,\\
          0,&\text{otherwise}.
     \end{cases}
$$
Then
$$
                    \operatorname{div}_\mu R
                               =Q_z W_Q+2\sum_A v_A W_A .                     \tag{5}
$$
For a direct verification the symmetric Hessian multiplying the two odd derivatives contributes zero. The $Q_z^2$ divergence on the reference density vanishes by the bracket identity for two divergence-free odd fields. Its action on the weight is $Q_z W_Q$. The rest follows from (2). Alternatively write the physical lift as $J$ and use the local version of [the module identity (7)](gauge_resolution.md#5-adding-the-global-supersymmetry-and-translation-ghosts). At this coefficient the two terms in $e^J\mathscr M_\rho$ read $-\sum q_i^*R^i+H_Q W_Q$, with $H_Q$ the linear lift of $Q_z$. Applying $\Delta_0$ gives the negative divergence plus $Q_z W_Q$. The translation differential acting on $\sum\tau_A W_A$ supplies the other term in (5). This verifies the sign in the consistency relation without a logarithm. The same identity holds after pairing with a test by integration by parts, including the derivative of the test.

By taking $z_x=\sum_j z_j f_j(x)$ in (4)–(5), with $z_j$ independent commuting source coordinates and $f_j$ specified spin sections, the coefficient of $z_jz_k$ polarizes two arbitrary profiles. This keeps the two orders for $j\ne k$ and one copy on the diagonal. The constant-box restriction is a chain substitution on the complex without ghost-antifield arguments since all the local differentials send $\tau_x$ to the same $2v$ there. The substitution does not identify distinct ghost antifields as canonical coordinates. With arbitrary local ghosts, the calculation of [gauge resolution (8)](gauge_resolution.md) holds with the graded tensor product of one $\mathcal K$ per site in place of the single global factor, because the four local bilinears have independent variables at different sites. The latter calculation concerns source cochains. It does not assert a lattice symmetry for arbitrary local parameters.

## 4. What can and cannot be reconstructed from constant ghosts

The actual seam drops out of $M_x$ and $v_x$ at constant-box ghosts, so the restrictions of (4) and (5) give exactly [BV (10)](bv.md#4-the-entire-weighted-master-defect) and the rigid consistency relation. In contrast, take a stencil with $N_{xy}\ne0$ and a nonzero $M_y$. Keep only the $\tau_x$ profile supported at $x$ in that direction. The mixed $\theta_x\theta_y$ coefficient of (3) is nonzero for a suitable component, already at trivial links away from the seam. This coefficient is invisible to the simultaneous constant restriction. Similarly (2) is a coboundary in the translation test, not a vanishing pointwise identity. Consequently a master estimate only after the global substitution cannot by itself supply the original local contact list.

[The exact check](check_gauge_resolution.py) computes the Laplacian of an exponential to fixed ghost order on a two-site skew difference with independent $M_x,M_y$ and both translation shifts. It detects the missing term if either endpoint is dropped from (3). It also checks the module formula on cochains with antifields and the CE Casimir identity on a singlet plus adjoint, and counts the torus kernel and two illustrative flux thresholds in [gauge resolution](gauge_resolution.md).
