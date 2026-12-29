# The compact BV identity over the charged vacuum quotient

Take the same ordered soft limit and the **principal-spinor** source in [Hyper lattice (1)](hyper_lattice.md). This note identifies the surviving density and its defect, on generic regular patches in [Hyper mass (5)](hyper_mass.md). We keep the two commuting spinor ghosts, the translation ghost, all unbroken site gauge ghosts and their duals. A finite term in the gauge-ghost antifield remains after subtracting a large scalar background. It is carried by the vector multiplets even in the presence of a curved hypermultiplet moduli space.

## 1. Variables, source and measure

Take $s=t^{-1/2}$. For the light spinors use the tangent frames and **both** projected fields $p,\xi$ of [Hyper tangent](hyper_tangent.md) with its Gaussian (6). In the source table the principal spinor is $\Psi=p/\sqrt2$ with correspondingly scaled dual. Take $q$ in the regular quotient chart and $u_x$ the horizontal offsets of Hyper mass (5), $u_0=0$. Use smooth orthonormal coordinates in $N_q$, with complex coordinates and hyper frame as in Hyper tangent (1)–(4). Use $B_i$ for the two internal vector coordinates $01,23$ of a real scalar vector, as in (1) of [Clifford](extended_clifford.md). Thus $B_i(q)$ at a vacuum is in $\mathfrak h$ and depends on the retained quotient point. Write $B_i(u_x)$ for the light vector slots in the same fixed basis of $\mathfrak h$.

Use the compact group $H$ and algebra $\mathfrak h$ of that patch. It acts trivially on the light matter and spinors. The residual source $S_*$ is the signed cotangent lift and quadratic term of Hyper lattice on this light system. Use the original clover restricted to $H$, the actual link law there and its group multiplication. The differences on light spinors are AP and on scalars periodic. On the light gauge and hyper scalar slots write $f_x$ in real tangent coordinates for the velocity **before centering**. Thus it is the real-coordinate form of $T_{I,x}\Psi_x+\tau_x^\nu\nabla^c_\nu B_I(u_x)$, using (9) of [Hyper classical](hyper_classical.md) on the neutral hyper slots. The rows affected by the modulus are
$$
 \begin{aligned}
       {\sf s}_*q&=0,\qquad
       {\sf s}_*u_x=f_x-f_0,\qquad x\ne0,\\
       {\sf s}_* c_{H,x}
          &=g V_x^i B_i(u_x)+g\tau_x^\mu T_{\mu,x}\Psi_x
                                  -\tfrac g2\tau_x^\mu\tau_x^\nu F_{\mu\nu,x}.
 \end{aligned}                                                     \tag{1}
$$
Here $F$ on the last line includes the lattice factor $g^{-1}$ in [Extended lattice (1)](extended_lattice.md). In the spin shift use the central differences of the offsets, the gauge clover and zero internal polynomial force. Algebraic spinors have zero velocity. The quadratic term is $\tfrac12\sum_x\theta_x^T M_{{\rm light},x}\theta_x$ on the principal spinors. The translation-ghost row is $\mathsf s_*\tau^\mu=V^\mu$ with the same local or global convention as in the input.

Let $\rho_*$ mean the integrand on the right of Hyper mass (3). Retain $q$ and replace $\mathcal J_H$ there by its integrand in $H^{4V}$ with probability Haar and the full complementary factor. Include the normalized root-offset Gaussian of Hyper mass (7) and the normalized Gaussian of Hyper tangent (6). Thus all constants in that vacuum coefficient, including $p_0^a$, are retained. Use flat reference in local quotient coordinates in $\Delta_*$ with the volume density included in $\rho_*$, or use the quotient volume as reference with the corresponding divergence. All weights and the spin polynomial are inside the density.

## 2. The projection statement

Use a smooth compact chart cutoff $\zeta(q)$ and tube cutoffs with product $\zeta_s$ including $\zeta$. Work over smaller patches of the generic regular set. Write $\Omega_s=\zeta_s\rho_{G,t} e^{H_G}$ with the actual full lift of Hyper lattice at this cutoff. This $H_G$ denotes a source, not a stabilizer group. Let $\Pi_s$ be the physical and gauge frame projection in section 3. Put
$$
 \begin{aligned}
    k_{s,x}&=g s V_x^i B_i(q),\qquad
                 K_s=-\sum_x\langle c^*_{H,x},k_{s,x}\rangle,\\
    J_s&=e^{-K_s}s^{-m}\Pi_s\Omega_s,\qquad
                 J_*=\zeta\rho_* e^{S_*},\\
    B_s&=-\sum_{e=(x,y)}
                \langle h_e^*,k_{s,x}h_e-h_e k_{s,y}\rangle,\qquad
    C_*=-g\sum_x\langle c^*_{H,x}, V_x^i B_i(f_0)\rangle .
 \end{aligned}                                                     \tag{2}
$$
The notation $B_i(f_0)$ is complex-linear on the velocity in real tangent coordinates. Then
$$
 \boxed{\begin{aligned}
    J_s&=J_*+O_\zeta(s^{-1}),\\
    e^{-K_s}s^{-m}\Pi_s\Delta_G\Omega_s
       &=\Delta_* J_s+(K_s,J_s)_*,\\
    e^{-K_s}s^{-m}\Pi_s\Delta_G\Omega_s-B_s J_s
       &=\Delta_* J_*+C_* J_*+O_\zeta(s^{-1}).
 \end{aligned}}                                                    \tag{3}
$$
The middle equality is exact. At fixed lattice the estimates are in the integral norm of every fixed formal and odd coefficient in the residual coordinates, also after fixed orders of local derivatives and fixed polynomial weights in $u$. Use the actual $J_s$ in the subtraction. For constant fundamental-box ghosts $B_s=0$ by centrality. In that case the finite $C_*$ term still occurs if vector multiplets remain. At $h=0$ all the large gauge parameters are absent. In particular there is no such contact on a fully broken branch. For a cochain placed inside the projected density one keeps all its product-rule terms.

## 3. Gauge frames and horizontal velocities

Use the charts (5) of Hyper mass and (4) of Hyper tangent, with smooth complements on the patches. Take fixed small tube radii in $|u_x|/s,|b_x|/s^2,|X_e|/s$, and cutoffs one on smaller tubes, equivariant in the fibers. Let $n_x$ denote a site frame coordinate around the identity coset, with lift $a(n)$ having differential the inclusion of $\mathfrak h^\perp$ there. Choose that group section independently of $q$ since $H$ is fixed in the quotient chart. Set
$$
           \alpha_x=\mathsf s n_x,\qquad
     a^{-1}c_x a-a^{-1}\mathsf s a=c_{H,x}-\omega_x,\qquad
                                     \omega_x\in\mathfrak h^\perp.
$$
Here $\mathsf s$ denotes the full velocity. The new ghosts are $\alpha,c_H$. In the site frames write $\phi_x^{\rm real}=v_x'$ for the right hand expression $s f_q(u_x/s)+b_x/s$ of (5) of Hyper mass, and $V_0=Q+P_\tau$ for the part of the field law excluding gauge. With $P_q^{\rm orb}$ the orthogonal projection to the real orbit directions, differentiation of $P_q^{\rm orb}(v'_x-s q)=0$ gives
$$
      P_q^{\rm orb}(\omega_x v'_x)
          =P_q^{\rm orb}(V_0 v'_x-s\dot q)
                       +dP_q^{\rm orb}[\dot q](v'_x-s q).          \tag{4}
$$
Here $\dot q$ is the derivative of the quotient point in its chosen section. It is obtained from the nearest zero projection at the root, independently of the gauge ghosts. At $v'_x=s q$ the map on the left of (4) is $s L_q$ on $\mathfrak h^\perp$. Its inverse is $O(s^{-1})$ on the smaller tubes. Hence (4) determines $\omega$ independently of $\alpha,c_H$. The full ghost coordinate change is invertible just as in [Principal BV section 3](principal_bv.md).

Perform the odd cotangent lift of the entire base change including those ghosts and the light spinor fields. The only derivatives of the new ghosts in principal spinors come through the scalar velocities at actual sites by (4) and the root projection. They annihilate the corresponding $M$ by Hyper tangent section 2. Thus the spin-quadratic term has no new gauge-ghost dual entries, and at zero heavy duals it gives (5) of Hyper tangent exactly.

Evaluate $n,\alpha,n^*,\alpha^*$ at zero, retaining the numerical orbit and Jacobian factors. This is the same chain projection as [Moving modulus section 3](extended_moduli.md). For precision, the velocity of $n$ is $\alpha$ and the velocity of $\alpha$ is $\mathsf s^2 n$, independent of $\alpha,c_H$ by gauge equivariance of the physical square. All the other transformed physical velocities at this frame use $V_0+\delta_{c_H}-\delta_\omega$ and the variations of the modulus-dependent frames. The differentiated ghost transformation gives
$$
              \mathsf s c_H=\operatorname{pr}_{\mathfrak h}
                                        (\omega^2+k'),             \tag{5}
$$
where $k'$ is the non-gauge term of the original $sc$ in the frame. The additional contribution $-\operatorname{pr}_{\mathfrak h}a^{-1}da(\mathsf s^2 n)$ vanishes at the identity section. The mixed bracket of $\omega$ and $c_H$ has no $\mathfrak h$ part and $c_H^2=0$. The discarded $n$ divergence contains $\alpha$, the $\alpha$ divergence is zero there, and the frame Haar and odd ghost Jacobians cancel in the differential. Integrate remaining heavy physical coordinates at zero heavy duals, with all remaining Jacobians included. Total derivatives in those fibers vanish by the tube cutoffs and Berezin integration. This gives
$$
                           \Pi_s\Delta_G\Omega_s=\Delta_*\Pi_s\Omega_s .
$$
It applies to these chart readings also with a residual cochain pulled into the integrand independently of the discarded pairs. It is not a claim about arbitrary evaluations of a BV pair at zero.

## 4. The first modulus derivative and the estimates

Use the following expansions with polynomial losses in $u,b,X$ on each shrunk tube. A transported scalar difference has leading terms
$$
                          L_q X_e+u_y-u_x ,
$$
since $H$ fixes the point and every horizontal vector. In particular its value is bounded in these units. In (4) and at the root this gives $\dot q,\omega=O(s^{-1})$. At each site the correction $s\omega_x q$ is killed by the horizontal projection. Taking the derivatives of the frame and the graph into account gives
$$
 \begin{aligned}
      s\,\operatorname{hor}_q(\dot q)&=f_0+O(s^{-1}),\\
      \mathsf s u_x&=f_x-f_0+O(s^{-1}),\\
      s\,d B_i(q)[\dot q]&=B_i(f_0)+O(s^{-1}).                    \tag{6}
 \end{aligned}
$$
Here $\operatorname{hor}_q$ projects the tangent of the section onto $N_q$. Indeed the derivative at a zero of the nearest-zero projection is the tangent projection, and that at the root differs by $O(|b_0|/s^2)$. Hyper tangent gives the contraction with the projected spinors and removes the orbital difference. For the second line project $v'_x-s q$ onto the horizontal frame. Its coordinates are exactly $u_x$. Every derivative of the frame multiplies a bounded offset with $\dot q=O(s^{-1})$. For the last line the projection of the vector scalar onto $\mathfrak h$ annihilates vertical variations since $\mathfrak h$ commutes with $x,y$. On this section $B_i(q)$ takes values in the fixed $\mathfrak h$.

At every site
$$
         \operatorname{pr}_{\mathfrak h} B_i(v'_x)
                                 =s B_i(q)+B_i(u_x)
$$
since the graph correction and $b_x$ are orthogonal to all vector $\mathfrak h$ directions by (2) of Hyper tangent. Thus (5) supplies the large gauge term in (2) exactly. With that term removed it gives (1) with error $O(s^{-1})$. The unbroken clover used throughout is the $\mathfrak h$ projection of the actual $G$ clover at $H$ links, equivalently the Lie projection in the restricted pricing representation with its inherited metric. Even if $H^0$ is not maximal in $G$ no larger algebra component is included. The difference from the projected clover at the displaced links is $O(s^{-1})$. Likewise the differential of the smooth subgroup projection on links is the orthogonal tangent projection at the subgroup with $O(s^{-1})$ error at the displaced links. This gives the link row. The entire spin shift, including the moment and superpotential terms, is handled by Hyper tangent section 2. In a spin translation the limiting transported projection is the AP difference because the light coordinates are fixed by $H$. The terms from $\omega$ and differentiated spin frames are $O(s^{-1})$. The algebraic partner also has this size of velocity in its moving projected frame. All these statements hold before integrating any of the remaining spinors.

For domination on the tubes the quartic equations can be written as
$$
                  F(v'_x)=D_{f_q(u_x/s)} b_x+F(b_x)/s^2 .
$$
The first term controls $|b_x|$ by compactness and the second costs $C\epsilon |b_x|$ at tube radius $\epsilon$. In the bond isolate the three orthogonal terms $L_q X_e$, $u_y-u_x$, $(h_e b_y-b_x)/s$. The graph increment has norm at most $C\epsilon |u_y-u_x|$ because $d r_q(0)=0$, and all other errors are at most $C\epsilon |X_e|$ by smoothness and the tube bounds. Thus the normal, link and rooted offset variables have a Gaussian majorant. All the numerical limits (6)–(8) of Hyper mass and their fixed light derivatives have $O(s^{-1})$ errors with polynomial losses against this majorant. This follows by Taylor expansion in the smooth charts and bounded inverses of the fixed-rank blocks. Gauge cutoffs use the smooth supported continuation. Derivatives of peripheral tube cutoffs are absorbed by the Gaussian tails.

For the spin estimates use the heavy congruence of Hyper mass section 3 in smooth kernel and complementary frames; the diagonalization of the mass is needed only to evaluate its Pfaffian. In the transformed density all coefficients after subtraction of $K_s$ are bounded with polynomial losses. Terms of order $s^{-1/2}$ are odd in the scaled heavy $L$ rows. There is an even total number of these rows. The leading term has only their pure site pairings. Thus the first possible integrated error is $O(s^{-1})$, also after a fixed number of derivatives. Equivalently, to read the remaining odd density in $p,\xi$, test against the finite basis of products in those coordinates before the congruence and recover each coefficient by Berezin duality. The same parity estimate includes these tests. This proves the first line of (3) by Hyper mass and Hyper tangent (6), and also
$$
           s\,\partial_{q^*}^L J_s=f_0^{\rm coord}J_*+O_\zeta(s^{-1}),
                                                                    \tag{7}
$$
where $f_0^{\rm coord}$ is the quotient-coordinate velocity with horizontal representative $f_0$.

Finally $\Delta_* K_s=(K_s,K_s)_*=0$. Apply the product rule to $e^{K_s}J_s$. The only residual occurrence of $c_H$ among the field velocities is the gauge part of the link variation, yielding $B_s J_s$ exactly. No spin-ghost dual occurs. The remaining bracket is $\sum_j\partial_{q_j} K_s\,\partial_{q_j^*}^L J_s$ in real quotient coordinates. Equations (6)–(7) give $C_*J_*$ with the sign in (2). This proves (3). All estimates are local on the indicated patches. Convergence of the whole vacuum and the exhaustion used in [the continuum limit](hyper_continuum.md) use the separate absolute bound of Hyper mass.
