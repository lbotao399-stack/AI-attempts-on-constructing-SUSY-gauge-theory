# The moving Cartan modulus contributes a BV contact

In the [unpinned extended limit](extended_mass.md), a term proportional to $t^{-1/2}$ occurs in the gauge-ghost row. Unlike the [fixed-background calculation](extended_reduction.md), its coefficient depends on a **retained coordinate**. In the rigid problem it is invisible on the residual physical fields, but differentiating the background leaves a finite contact on the gauge-ghost antifield. We compute it on the density, including the spin equation terms and both choices of the microscopic vertex.

## 1. Residual coordinates

Use exactly the assumptions, normalizations and chart (5) of Extended mass, $p=2,6$ and $s=t^{-1/2}$. To distinguish a velocity from this scale denote the combined odd derivation by $\mathsf s$. Use [Extended lattice (1)–(4)](extended_lattice.md) including the $c$ row, with the canonical principal spinors $\Psi=\eta/\sqrt2$. The constant spinor-coordinate normalization of the density is retained. Use [BV (1)](bv.md) and do not integrate any formal ghosts.

Let $b_I(q)$ denote the internal vector coordinates of a tuple of $p$ real Cartan columns $q$ in the convention of [Clifford section 1](extended_clifford.md). Thus $b_{0i}$ in increasing pair coordinates means $(q_{2i-1}+i q_{2i})/2$ and the complementary pair uses the conjugate on real coordinates. Continue the map complex linearly on velocities. The subscript $I$ is the internal coordinate index. It is unrelated to the site normal $b_x$ of (5). Write $u_{I,x}=b_I(u_x)$, in particular $u_{I,0}=0$.

Retain $q$ in a relatively compact chart of regular tuples in $\mathfrak t^p/\mathcal W_G$, the Cartan differences $u_x$ for $x\ne0$, links $h_e$ in $H=Z_G(T)$, **all** Cartan principal spinors and algebraic partners, the $\mathfrak t$ gauge ghosts $c_H$, spin and translation ghosts, and their dual coordinates. Use the following reference for the light density $\rho_*$. Take the right hand law of [Extended mass (2)](extended_mass.md) with the **unnormalized** vacuum factor $C_p\mathcal J_\bullet$. More explicitly:

* Replace $\mathcal J_\bullet$ by its integrand with product probability Haar, with $\widetilde p_{\mathfrak m}^h$ retained on the original branch. Replace $p_0^{hr}$ in $C_p$ by the whole Cartan spin exponent with its inherited Berezin volumes, including the algebraic partners.
* Multiply by the normalized $q$ and $u$ laws in (7)–(8) there. Use $dq$ on a local section of the quotient with the sheet count $|\mathcal W_G|$ multiplying the normalized full-space Gaussian there. Equivalently work on the regular cover using the $1/|\mathcal W_G|$ already in $C_p$ and the full Gaussian in $q$.
* In the BV divergence $\Delta_*$ use Haar and flat reference in the specified charts. The Gaussian and all link weights **belong to the density**. Thus variations of the original residual determinant differentiate its weighted coefficient, also at rank loss.

For the residual field law $\mathsf s_*$ use Extended lattice (1)–(3) on the Cartan group variables and spinors. Restrict the original clover and Haar to $H$ and keep its group law on links. Here $\mathfrak h=\mathfrak t$ is abelian and every component of $H$ acts trivially there. Thus spinor and scalar differences are respectively AP and periodic with no color matrix in the site frames. In the internal rows put
$$
 \begin{split}
       f_{I,x}&=T_{I,x}\Psi_x+\tau_x^\mu(\nabla_\mu^c u_I)_x,\\
       \mathsf s_* q&=0,\qquad
       \mathsf s_* u_{I,x}=f_{I,x}-f_{I,0}\quad(x\ne0),\\
       \mathsf s_* c_{H,x}
            &=g V_x^I u_{I,x}+g\tau_x^\mu T_{\mu,x}\Psi_x
                         -\tfrac g2\tau_x^\mu\tau_x^\nu F_{\mu\nu,x}.
 \end{split}                                                       \tag{1}
$$
Use $F_{\mu I}=\nabla^c_\mu u_I$ and $F_{IJ}=0$ on the residual spin row. In the ghost law $V_x^I$ is the internal part of the original bilinear. Use the original $\mathsf s_*\tau_x^\mu=V_x^\mu,\ \mathsf s_*z=0$. Write $S_*$ for the resulting linear lift **plus** $\theta^T M\theta/2$ on the Cartan principal spinors. In particular no spinor is removed with $u_0$. The central gauge law at the reference site has no scalar term.

## 2. Statement with the two contacts

Use compact cutoff $\zeta(q)$ in the indicated chart and smooth tube cutoffs as in section 3, with product denoted by $\zeta_s$. Let $\Omega_s=\zeta_s\rho_{G,t} e^{S_G}$ with the full Extended lattice lift and the actual weight for the chosen vertex. Write $\Pi_s$ for the frame and heavy projection below. It includes the numerical volume factors and no division by a spin density. Set
$$
 \begin{split}
      k_{s,x}&=gs V_x^I b_I(q),\qquad
            K_s=-\sum_x\langle c^*_{H,x},k_{s,x}\rangle,\\
      J_s&= e^{-K_s}\,t^{pr/2}\Pi_s\Omega_s,\qquad
            J_*=\zeta\rho_* e^{S_*},\\
      B_s&=-\sum_{e=(x,y)}
             \langle h_e^*,\,k_{s,x}h_e-h_e k_{s,y}\rangle,\\
      C_*&=-g\sum_x\langle c^*_{H,x},V_x^I f_{I,0}\rangle .
 \end{split}                                                       \tag{2}
$$
The link pairing denotes the cotangent evaluation on the two endpoint tangents. Then
$$
 \begin{aligned}
       J_s&=J_*+O_\zeta(s^{-1}),\\
       e^{-K_s} t^{pr/2}\Pi_s\Delta_G\Omega_s
               &=\Delta_*J_s+(K_s,J_s)_*,\\
       (K_s,J_s)_*&=B_s J_s+
             \sum_i(\partial_{q_i}K_s)(\partial_{q_i^*}^L J_s),\\
       e^{-K_s} t^{pr/2}\Pi_s\Delta_G\Omega_s-B_s J_s
              &=\Delta_*J_*+C_* J_*+O_\zeta(s^{-1}).
 \end{aligned}                                                     \tag{3}
$$
The middle two lines are exact. The index $i$ there runs over real Cartan tuple coordinates, with complex-linear convention for $b_I$. The error is per fixed formal coefficient, in the integral norm on the remaining light coordinates, with arbitrary fixed polynomial weights on $u$ and any fixed finite order of light derivatives. Use the same chart in all differentiations. When testing the defect one must subtract $B_s J_s$ with the **actual** $J_s$, since $B_s$ can grow linearly in $s$. At rigid ghosts $B_s=0$ because $V_x^I$ is periodic and constant and $H$ fixes $b_I(q)$. In general $C_*$ still remains.

## 3. Projection and estimates

Use the construction of [Moving-frame BV sections 2–3](higgs_reduction_bv.md) and [Principal BV section 3](principal_bv.md) with the following specifics. Cut the coordinates in Extended mass (5) off at small fixed relative sizes
$$
           |u_x|\le\epsilon s,\qquad
           |b_x|\le\epsilon s^2,\qquad |X_e|\le\epsilon s ,
$$
with inner tubes on which those cutoffs are one. Use invariant cutoffs on the normal fibers. Here $\epsilon>0$ depends only on the compact modulus patch. Let $n_x$ be group-section coordinates with local lift $a_x$ through identity and differential at zero the inclusion of $\mathfrak m$. Use the new odd coordinates $\alpha_x=\mathsf s n_x$ and $c_H$ so that
$$
      c'_x=\operatorname{Ad}(a_x^{-1})c_x-a_x^{-1}da_x(\alpha_x)
                                       =c_{H,x}-\omega_x ,
                         \qquad \omega_x\in\mathfrak m.
$$
Write $V_0=Q+P_\tau$ for the part of the field law without the gauge rotation. Denote the actual site tuple in its frame by $v_x=s q+u_x+b_x/s$. For $P_q$ the orthogonal projection to $L_q\mathfrak m$, differentiation of the slice condition gives
$$
           P_q[\omega_x,v_x]=P_q(V_0 v_x-s\dot q)
                               +dP_q[\dot q](v_x-s q),
                \qquad \dot q=\mathsf s q .                          \tag{4}
$$
Use the site frame on the right. The root quotient is independent of the gauge ghost. The linear map on the left has inverse of size $O(1/s)$ since its leading term is $s L_q$, uniformly on the tubes made smaller if necessary. This fixes $\omega$ independently of $\alpha,c_H$. The broken ghost change is invertible. The $\mathfrak t$ part of the differentiated original ghost law at $n=\alpha=0$ is
$$
       \mathsf s c_H
          =\operatorname{pr}_{\mathfrak t}(\omega^2+k'),             \tag{5}
$$
where $k'$ is the $H$-frame value of Extended lattice (3) without $c^2$. Indeed $c_H^2=0$, mixed brackets belong to $\mathfrak m$, and $\operatorname{pr}_{\mathfrak t}a^{-1}da(\mathsf s^2 n)=0$ in this evaluation. Before evaluation the latter term is independent of $\alpha,c_H$, by the ghost-independent square on the physical coordinates in Extended lattice (5).

Use the odd cotangent lift before setting $n,\alpha,n^*,\alpha^*$ to zero. Derivatives of the transformed ghosts in the principal spinors are linear combinations of the $T_I$ at actual sites, through the scalar velocities. They annihilate $M$ by Clifford (4). Thus the quadratic term creates no new antifields on the transformed ghosts. The frame component of the scalar Jacobian and its odd ghost Jacobian cancel in chart derivatives as in Moving-frame BV. The $n$ divergence contains $\alpha$ and the $\alpha$ divergence of $\mathsf s^2 n$ vanishes. All remaining projected terms are independent of $\alpha$ there. Keep the same numerical orbit factors as in Extended mass. Integrate the heavy physical coordinates at zero heavy antifields, using the **original principal** and algebraic Cartan variables to define the residual duals. Use any convenient odd shear afterwards for the fiber integration. Total derivatives in the heavy coordinates integrate to zero by the tube cutoffs or Berezin integration. Thus
$$
                          \Pi_s\Delta_G\Omega_s=\Delta_*\Pi_s\Omega_s .
$$
The proof applies with an extra residual cochain pulled into this chart, independent of the omitted frame pairs. On such inputs retain its own brackets in differentiating (3). No assertion is made about evaluating a general cotangent pair at zero in an arbitrary BV expression.

On these tubes estimates below allow polynomial losses in $X,b,u$ at fixed orders. The root projection and (4) give $\dot q,\omega=O(s^{-1})$, since $V_0 v_x$ is bounded in these units. In particular the transported $s q$ in a difference has its constant term canceled. Its first variation is in $\mathfrak m$. In the chosen frame $\operatorname{pr}_{\mathfrak t}v_0=s q$ **exactly**, also as $N_q$ varies. Thus
$$
       s\, b_I(\dot q)
           =\operatorname{pr}_{\mathfrak t}
                 (V_0 X_{I,0}-[\omega_0,X_{I,0}])
           =f_{I,0}+O(s^{-1}) .                                    \tag{6}
$$
Here $X_{I,0}=b_I(v_0)$ denotes the internal scalar at the root. The corrected velocity may include the $\mathfrak t$ rotation, whose projected commutator vanishes. The projection of the large scalar against any broken rotation is zero. The same calculation at $x$ with $s q$ subtracted gives the difference in (1).

In (5) the first scalar term gives $k_{s,x}+g V_x^I u_{I,x}$ exactly. Projecting the remaining clover and spin terms costs $O(s^{-1})$. In a mixed curvature the first change of the transported $s q$ lies in $\mathfrak m$. In internal brackets a commutator of the large value with a broken field has zero Cartan projection. Other broken scalar entries are of size $O(1/s)$. On the link use the differential of the smooth subgroup projection at $h_e$, the Cartan projection in invariant coordinates, with correction $O(1/s)$ at the given link. This proves convergence to (1) of the entire projected source **after removing $K_s$**, including the projected spin law in both principal and algebraic coordinates. The surviving quadratic term is the exact Cartan one.

To justify the estimates under integration, expand the bracket at $s q$. Beyond $J'_q b_x$ the remainder is at most $C\epsilon |b_x|$. In the bond keep $L_q X_e$, $u_y-u_x$ and $(\operatorname{Ad}(h_e)b_y-b_x)/s$, which are mutually orthogonal. The error is at most $C\epsilon |X_e|$. The strict normal singular bounds, the rooted graph Laplacian and a small enough $\epsilon$ therefore give a Gaussian majorant in all $X,b,u$. The Jacobians and the energies differ from their leading forms by $O(1/s)$ with polynomial losses, as do fixed light derivatives. For (1) of Extended mass the cutoff is eventually zero on the whole small tube. In the inverse color matrix there use congruence with $I$ on $\mathfrak t$ and $1/s$ on $\mathfrak m$. Its quadratic form is the squared norm of the scaled argument plus the sum of squared brackets with $v_{x,i}$. The $\mathfrak m$ block is bounded below and the scaled $\mathfrak t$ block includes the identity. For large $b_x/s$ the bound on the inverse may cost a polynomial in $|b_x|$, since the bracket with a Cartan argument costs at most $C|b_x|/s$ and the identity bounds that argument first. Differentiating the congruenced inverse thus costs only a polynomial. The entries of $B-\Pi_{\mathfrak t}$ and their derivatives are $O(1/s)$ with those losses by comparison to the block diagonal limit. This verifies the bounds also for the filtered action.

Finally (11) of Extended mass uses a fractional rescaling of the broken $L$ rows. Any term of order $s^{-1/2}$ in the resulting integrand is odd in those rescaled coordinates. A full nonzero integral in their even number requires even parity in them, so the first surviving error is $O(s^{-1})$. All operations are finite at each formal degree. Gauge weights with derivatives use the smooth supported continuation. Tube boundary derivatives use the Gaussian tails. This proves the first line of (3) and, by (6), the stronger identity
$$
                  s\,\partial_{q^*}^L J_s=f_{0}^{\rm real} J_*
                                                 +O_\zeta(s^{-1}), \tag{7}
$$
where $b_I(f_0^{\rm real})=f_{I,0}$ in complexified real coordinates. The $q^*$ derivative acts on the linear modulus velocity only.

## 4. The finite term and its sign

Since $\Delta_* K_s=(K_s,K_s)_*=0$, differentiating $e^{K_s}J_s$ proves the second line of (3). There is no $z^*$ in $J_s$. The gauge ghost occurs only through the link transformation among the residual field velocities. All other light adjoint actions of $\mathfrak t$ vanish, including on $c_H$. As in [Central gauge term (5)](extended_reduction.md), the odd derivative through the link antifield gives $B_s J_s$. The remaining contribution is the $q$ derivative in (3), with positive canonical derivative sign on an even $q$. Inserting (7) gives $C_* J_*$. This proves the last two lines.

One check uses just the residual table at $\tau=0$ **after** taking the square. The new term in $\mathsf s_*^2 c_{H,x}$ compared with a scalar without the root subtraction is
$$
                         -g V_x^I T_{I,0}\Psi_0 .
$$
All other terms cancel at that degree since $V_x^A T_{A,x}=0$, including the translation-ghost derivative of the one-translation term in (1). The coefficient in $\Delta_*J_*$ therefore has the **positive** sign on $g c_{H,x}^* V_x^I T_{I,0}\Psi_0$. The finite $C_*J_*$ cancels it exactly, in agreement with the original $c^*$ square in [Extended lattice (6)](extended_lattice.md). Constant ghosts do not by themselves remove this test. For example for rigid ghosts an antifield with zero sum over sites kills this contact, but the formal constant gauge-ghost slot need not do so. A [component check](check_extended_moduli.py) includes a nonzero rigid example.

The calculation uses regular charts. On overlaps the Weyl action rotates $q$ and the Cartan fields and conjugates the links simultaneously. Equations (1)–(7) transform by the cotangent rule. One may exhaust the charts for the leading physical laws by Scalar tails. The derivative estimates are local on the regular set; they do not give uniform bounds on a singular choice of frame across a wall.
