# Compact-link BV and the R group of full hypermultiplets

Take (1)–(2) of [Hyper classical](hyper_classical.md) with compact $G$, invariant metric and supported gauge weight of [Regulator](regulator.md), positive $g$, soft mass squared $t>0$ and all four AP spin cuts. Use the original doubled half-overlap. There is **no** integration over a parent set of spin colors or over formal ghosts. [Component code](hyper_model.py) supplies the full symmetric Hessian, potential, chiral vertex, color generators, scalar constraint differential and unintegrated skew matrix. The scalar integral is absolutely finite coefficient by coefficient for $t>0$; the large-$t$ and isolated-zero results of Regulator section 4 apply.

## 1. The original source

Use the exact compact rows of [Extended lattice (1)–(3)](extended_lattice.md), with the following changes.

* Use the slot spaces (5) of Hyper classical and the isometries (9) there. The gauge and derivative terms act in the indicated representations. All internal brackets are (1) there. Use the actual principal spinors $\Psi=\eta/\sqrt2$ in those rows, including the link, internal and gauge-ghost velocities. The auxiliary $\chi$ transforms under the gauge rotation and is held fixed by supersymmetry and translations. On each spin derivative and shift use the AP continuation. The scalar derivatives are periodic.
* Take exactly two four-component commuting spin ghosts, four odd translations and the odd $\mathfrak g$ gauge ghost. One spin section on a fundamental box with signed continuation is used in the rigid problem, and there is also a local profile version. Besides $s c$'s gauge term use $gV^i B_i+g\tau^\mu T_\mu\Psi-g\tau^\mu\tau^\nu F_{\mu\nu}/2$ at the site, where $i=01,23$. Keep $s\tau^\mu=V^\mu$ and all ghost antifields.
* The scalar arguments of the weight include the full (3) of Hyper classical, including its hyper moment triplet. The odd vertices in the weight use $L=\eta+\chi$ and both derivatives of (2) there. Only the velocity table uses the isometric embedding into four spin slots.

Use the convention of [BV (1)](bv.md), with $H_1$ the complete signed cotangent lift and $H_2=\tfrac12\sum_x\theta_x^T M_{{\rm res},x}\theta_x$ for the **canonical** principal variables of Hyper classical (10)–(12). Set $H=H_1+H_2$. With $\rho$ the entire lattice density relative to Haar, real scalar Lebesgue and ordered Berezin volume, the following prescription gives every formal coefficient:
$$
 \begin{split}
 e^{-H}\Delta(\rho e^H)
  ={}& Q\rho+\sum_{\nu,x}\tau^\nu_x(P_{\nu,x}+D_{\nu,x})\rho
                   -\rho\sum_j q_j^*s^2 q^j
                   -\sum_x\theta_x^T M_{{\rm res},x}\partial^L_{\Psi_x}\rho\\
     &-\tfrac12\rho\sum_{\nu,x,y}\theta_x^TN_{\nu;xy}
            (\tau^\nu_x M_{{\rm res},y}-\tau^\nu_y M_{{\rm res},x})\theta_y .
 \end{split}                                                       \tag{1}
$$
Here $D_{\nu,x}$ is the link divergence of [Profiles (2)](profiles_bv.md) and $N_{\nu;xy}$ the signed central hopping on each actual spinor module. Site-frame matrices act from the rightmost site to the leftmost one. The skew hopping is spin independent and commutes with the color complex structure. In a rigid test the last line and the total translation divergence vanish.

To verify (1), the proof of Extended lattice (4) uses the following properties, all preserved here. The physical off-diagonal $Q$ entries have no self derivatives. The link rotations are Haar rotations. Translations on matter have no diagonal hopping, and the gauge algebra has zero trace. The derivative of the ghost row with respect to the principal spinors is a linear combination of $T_\mu$ rows. This and all boson spinor derivatives annihilate $M_{\rm res}$ by (9)–(10) of Hyper classical. The spin shift is independent of spinors and the remaining bracket with the hopping yields the last line by transpose. Differentiating the original $\rho$ includes the derivative of the overlap sign, the collar, **both** interactions, and the soft mass, without logarithmic division. Thus $\Delta(\rho e^H)$ is $\Delta$-closed across all zeros. The projected square in Extended lattice (5) applies to every physical field. Equation (6) there on $c$ still uses only the gauge-vector rows by $V^A T_A=0$. In particular the internal $V^i$ cannot be discarded in the two-spin-ghost test. The scalar square at zero translations after the full square is exactly zero, since $Q^2 B_I=-V^C F_{CI}$ uses only the local curvature and no difference of a product. Formula (1) is a defect identity, and does not imply its right hand side is zero.

## 2. Exact global R transformations on the summed coordinates

On the measured spinors and on the commuting ghost columns, consider
$$
 R=\operatorname{diag}(e^{i\alpha}U,e^{-i\alpha} I_2)
         \in SU(4),\qquad
 U=\begin{pmatrix} a&-\bar b\\ b&\bar a\end{pmatrix}\in SU(2),
      \qquad S=R\otimes P_++\bar R\otimes P_- .                   \tag{2}
$$
Use the restricted action through (9) of Hyper classical, including the ghost subspace $z^2=z^3=0$. It is $S$ on the vector spinors, $e^{-i\alpha\Gamma}$ on each hyper spinor, and the induced exterior-square action on the internal scalars:
$$
               \varphi\mapsto e^{2i\alpha}\varphi,\qquad
               \Phi\mapsto a\Phi-\bar b J\bar\Phi .
$$
The second row is real orthogonal since $J$ is real skew orthogonal. To see the restriction directly, $X^{12}=\bar\phi_3/\sqrt2$ and $X^{13}=-\bar\phi_2/\sqrt2$. The gauge links and gauge and translation ghosts are unchanged by this physical rotation.

Let $O$ be the resulting ten-vector action, identity on spacetime. In the Clifford basis,
$$
       S^T \sigma_A S=O_A{}^B\sigma_B,\quad
       M(S z)=S M(z)S^T,\quad V^A(S z)=O^A{}_B V^B(z).              \tag{3}
$$
The first identity follows from unitarity on $C\gamma_\mu$, exterior square on $E$ and preservation of the four-volume form on $E*$. The identity for $\sigma_4$ gives the inverse-transpose law on the tilded matrices, proving the other assertions since $O$ preserves the internal metric. This proves covariance of the full spin transformation, including the quadratic contact. It also proves invariance of the Yukawa and Hessian combination, by contracting the internal spin part of Hyper classical with $B_I$. The color operations commute with the rotation within each vector type. In the unreduced system the additional term $\Omega$ is invariant under (2), which acts in $SO(4)$ on the four real hyper columns. Thus the restricted scalar potential and the common mass are invariant too.

Use the summed polynomial
$$
                  \rho_\Sigma=W_g e^{-S_s}e^{\mathcal Y(L)}
                                               \mathcal B_D(L)
$$
with [Summed density (1)](summed_density.md) for the real adjoint twice and $W$ once. The transformation (2) on **unscaled** $L$ and the scalars satisfies
$$
    \rho_\Sigma(S\cdot)=e^{-i\alpha(2\nu_{\rm ad}-\nu_W)}
                            \rho_\Sigma,\qquad
                   \nu_R=\operatorname{Tr}\Gamma(1-D_R).           \tag{4}
$$
Indeed the $SU(2)$ determinant character is trivial since both copies have the same operator, and the three axial characters in [Summed BV (3)](summed_bv.md) have charges $1,1,-1$. The trace on $L$ itself vanishes and there is no ordinary scalar Jacobian. This is a compact constant transformation, also at nonzero index. On a common smooth instanton sector of charge $k$ in $SU(N)$ with $f$ defining pairs, the exponent integer is $(4N-2f)k$. The [simultaneous index hypotheses](common_index.md) are required to replace the actual traces by this formula throughout a collar. In particular $f=2N$ cancels on those sectors. This is a global statement and does not couple $SU(2)_R$ to background gauge bundles.

Introduce odd rigid R algebra ghosts with gauge-type square as in [Flavor BV](flavor_bv.md) and cotangent action $H_R$, rotating **also** $z$ by (2). Use the summed version $H_\Sigma$ of section 1 without $H_R$, namely the velocity table with $\Psi=L/\sqrt2$, its dual scaling and the same $M_{\rm res}$. Then $(H_R,H_\Sigma)=0$ identically by (3), including both endpoints, $s c$ and the bilinear $s\tau$. No central derivative of a product is used. The trace on the two commuting ghost spinors also vanishes. For axial ghost $\epsilon$ with angle generator $i\Gamma$ the weighted identity is
$$
  \Delta_\Sigma(\rho_\Sigma e^{H_R+H_\Sigma})=
       e^{H_R}\Delta_\Sigma(\rho_\Sigma e^{H_\Sigma})
                -i\epsilon(2\nu_{\rm ad}-\nu_W)\rho_\Sigma e^{H_R+H_\Sigma}.
                                                                    \tag{5}
$$
This follows by the product identity, (4), and the ordinary nilpotent compact Lie action. The trace insertion is absent for a purely $SU(2)_R$ ghost. The nonzero lattice supersymmetry defect on the right is still required.

## 3. Recovering principal sources

Equations (1) and (5) describe different source choices even when the R ghost is set to zero. There is an exact comparison. Use unscaled $(\eta,L)$ and dual coordinates $(\varpi,\theta_L)$ of [Summed BV section 1](summed_bv.md). Thus before the restriction, the canonical $\Psi$ antifield in section 1 here equals $\sqrt2(\varpi+\theta_L)$. Write $\Pi$ for integration of $\eta$ at $\varpi=0$ and start without R. Define the odd coefficient $\ell$ by the identity
$$
           H|_{\varpi=0}=H_\Sigma+\ell^T(\eta-L).
$$
For clarity, $\ell^T f$ has the $Q$ link and scalar velocities on $f/\sqrt2$, the spin translation $-\theta_L^T\tau^\nu\nabla_\nu^c f$, and the **additional** term
$$
                -\sum_x c_x^* g\,\tau_x^\mu T_{\mu,x} f_x/\sqrt2 ,
$$
where the last row uses the gauge part of (5) of Hyper classical. This term comes from the completed gauge ghost. The gauge, independent spin shifts and quadratic terms agree at the restriction. Thus $\ell$ is independent of the spin variables.

Put $P=\exp(\mathcal Y(L)+H_\Sigma)$ and let $T_\ell$ translate $L$ to $L-C^{-1}\ell$ only. With $\mathcal C_\ell=e^{-\ell^TC^{-1}\ell/2}P T_\ell P^{-1}$ we have
$$
 \begin{aligned}
   \Pi(\rho e^H)&=\mathcal C_\ell\,\rho_\Sigma e^{H_\Sigma},\\
   \Pi\Delta(\rho e^H)
       &=\mathcal C_\ell\Delta_\Sigma(\rho_\Sigma e^{H_\Sigma})
                 +[\Delta_\Sigma,\mathcal C_\ell]\rho_\Sigma e^{H_\Sigma}.
 \end{aligned}                                                     \tag{6}
$$
This is [Summed density (3)](summed_density.md) followed by the Berezin chain identity. If the open R lift of Flavor BV on the doubled variables is included, take $H_R+H_\Sigma$ in place of $H_\Sigma$ on the right and in $P$. Indeed separate the positive block of (2) into the real skew and imaginary symmetric infinitesimal generators, lift the latter by the axial table, and use the open quadratic term of Flavor BV on each eligible pair. It vanishes at $\varpi=0$, while the sum transforms exactly by (2). The R lift of the gauge and ghost coordinates uses (3). The formula for $\ell$ is unchanged. In particular (6) retains the differentiations of the coefficients of $\ell$ and does not assert an exact compact R action on the original principal-spinor table alone. The physical source version with independent $\eta,\chi$ marks is [Summed BV (9)](summed_bv.md) with the same replacement.

The [finite checks](check_hyper_lattice.py) include the chiral and scalar transformation matrices, spinor duals, compact link compensation and a full AP box.
