# The BV map through a large real orbit

We use [Higgs reduction](higgs_reduction.md), the left derivatives of [BV (1)](bv.md), the full matter table and the commuting spin profiles and odd translations of [Profiles](profiles_bv.md). The section of the orbit moves under supersymmetry. Freezing it while keeping the original gauge-ghost law in the smaller algebra gives the wrong finite-source formula. Here we compute the correction and a weighted chain identity.

## 1. Precise scope

Write $S_R$ for the **source exponent** $H_1+H_2$ of Profiles on the large theory. We keep this table also for the deformed density $\rho_R$ of Reduction (2)–(3), with $\mathcal W=0$. Its defect differentiates all the deformations. Write $S_H$ for the corresponding smaller table. We will define a map $\mathcal P_R$ on the large density with its full source exponential, also allowing insertions from the residual coordinates. The map includes the normalization $C_{G,H}^{-V}$ of Reduction (4). For clarity use smooth tube cutoffs $\zeta_R$ supported in the coordinates of Reduction and identically one on smaller tubes.

**Theorem.** With the source definitions below, on this family of densities
$$
 \begin{aligned}
  \mathcal P_R(\zeta_R\rho_R e^{S_R})
       &=\rho_H e^{S_H}+O(R^{-1}),\\
  \mathcal P_R\Delta_G(\zeta_R\rho_R e^{S_R})
       &=\Delta_H\mathcal P_R(\zeta_R\rho_R e^{S_R})\\
       &=\Delta_H(\rho_H e^{S_H})+O(R^{-1}).
 \end{aligned}                                                     \tag{1}
$$
Use densities relative to the respective reference volumes, with the transformation rule in section 3. These are coefficientwise estimates with every fixed number of residual matter, link and source derivatives in the smooth polynomially weighted integral norms of Reduction. The same chain identity holds after multiplication **inside** by a residual cochain pulled back in the adapted coordinates. There is no requirement that a finite master defect vanish. Applying $\Delta_H$ to the second line gives exactly zero. With the cutoff removed at the level of observables, derivatives of the cutoff have rapidly vanishing contributions.

In particular the limiting density and the limiting weighted Ward and consistency equations are precisely the smaller interacting equations, with the **same** spin ghosts, $s\tau=2z^T C\gamma z$ and the two quadratic antifield tensors. This includes coincident source coefficients of the exponentials. A projection of one logarithmic term at a time is not the operation in (1).

## 2. Coordinates for the gauge ghosts

First work in a section at $w$. Suppress site indices when no hopping occurs. Let $n$ denote real normal coordinates on $G/H$ near the identity coset, with section $a(n)=\exp(n)$ for $n\in\mathfrak m$ near zero. The original scalar is $a(n)\Phi$ with
$$
       \Phi=R w+u+i b/R,\qquad \operatorname{pr}_T\operatorname{Re}\Phi=0 .
$$
Use this same frame on every other field, and at the two endpoints of a link. A real projection on a formal variation means the complexification of the map on real coordinates. For example for the two scalar columns take the half sum of their variations to obtain the variation of the real part.

Denote the rigid field variation by $V_0=Q_z+P_\tau$ in the moving frame, before correcting for frame motion. Set
$$
 \begin{aligned}
   D_\Phi X&=\operatorname{pr}_T\operatorname{Re}(X\Phi),
                            && X\in\mathfrak m,\\
   \omega&=D_\Phi^{-1}\operatorname{pr}_T\operatorname{Re}(V_0\Phi),
           &\quad& D_\Phi=R L+\operatorname{pr}_T(\,\cdot\,\operatorname{Re}u).
 \end{aligned}                                                     \tag{2}
$$
Choose a sufficiently small fixed relative tube, so $D_\Phi$ is invertible there. The odd parameter $\omega\in\mathfrak m$ of ghost number one is completely determined by the fields and the rigid ghosts. The new gauge ghost coordinates are
$$
  \alpha=s n,\qquad A=a^{-1}s a,\qquad
      c'=a^{-1}ca-A=c_H-\omega,\qquad c_H=\operatorname{pr}_{\mathfrak h} c'.
                                                                    \tag{3}
$$
Indeed varying the slice equation gives $0=\operatorname{pr}_T\operatorname{Re}(V_0\Phi)+D_\Phi\operatorname{pr}_{\mathfrak m}c'$. An $\mathfrak h$ action is tangent to the slice. Conversely given $\alpha,c_H$ recover $c$ from
$$
                     c=\operatorname{Ad}_a(c_H-\omega+a^{-1}da(\alpha)).
$$
The broken block of this affine ghost transformation is invertible since $\operatorname{pr}_{\mathfrak m}a^{-1}da$ is a frame on the local orbit coordinates. Field dependence of the shift, including dependence on actual odd spinors, is allowed in this triangular coordinate change.

On all physical fields in the moving frame use
$$
                 s'= V_0+\delta_{c_H}-\delta_\omega .               \tag{4}
$$
Here $\delta$ includes the two endpoint actions on a link, and one takes the induced differential of (6) of Reduction for $h,X$. This formula is independent of $n,\alpha$. The remaining ghost transformations are
$$
 \begin{split}
       s n&=\alpha,\qquad s\alpha=\mathcal F=s^2 n,\\
       s c_H&=c_H^2+\operatorname{pr}_{\mathfrak h}\omega^2
                     -\operatorname{pr}_{\mathfrak h}a^{-1}da(\mathcal F).
 \end{split}                                                       \tag{5}
$$
To check the sign put $\bar c=a^{-1}ca$. Then $s\bar c=\bar c^2-A\bar c-\bar c A$ and $sA=-A^2+a^{-1}s^2a$. Thus $s c'=(c')^2-a^{-1}s^2a$. Use $[\mathfrak h,\mathfrak m]\subset\mathfrak m$ and the fact that $s^2$ is an even derivation. The even vector $\mathcal F$ is independent of $\alpha$ and $c_H$: by equivariance the square on original physical fields is independent of the gauge ghost, as in Profiles (4). In particular no assumption of a nilpotent lattice SUSY variation was made in (5).

At $n=0$ the last term of (5) vanishes since $da_0$ is the inclusion of $\mathfrak m$. The residual law is therefore
$$
                         s c_H=c_H^2+
                                    \operatorname{pr}_{\mathfrak h}\omega^2 .
                                                                    \tag{6}
$$
The square means the half graded bracket. For example if two independent odd coefficients of $\omega$ point along broken rotations in the 13 and 23 planes of $SO(3)$ then their product has an unbroken 12 component. The correction at finite $R$ need not vanish even though it will decay. The prescription at any other orbit point is obtained by translating the section so that it has horizontal derivative there. Because (2), (4), (6) transform by the corresponding $H$ representations, this gives the same residual density up to an $H$ frame change.

## 3. Why the density differential passes through

Take the cotangent lift of the entire change of base coordinates (2)–(3), with parity shifted duals as in BV. The linear antifield Hamiltonian then has the coordinate expressions (4)–(5) by the vector-field transformation rule. The quadratic term has **no** new $\alpha^*$ or $c_H^*$ contributions. To see this, the new ghost coordinates depend on a principal spinor only through the spinor derivative of $V_0\operatorname{Re}\phi$ in the orbit velocity. In that derivative the only rows are linear combinations of $z^T C P_\sigma$ on matter spinors. They annihilate $M_\psi=-8(z_+z_-^T+z_-z_+^T)$ exactly, as in Profiles (3). The gauge rotation of the spinors preserves the color identity of $M$. The new boson coordinates are independent of the odd spinors, and $H_2$ acts only on principal spinors. This proves the claim including cross terms. It is important here that the source table uses the **principal fields**, even though the action uses (3) of Reduction in the vertex.

For reference volumes one can work throughout with coordinate densities. In the formula for $\Delta$ multiply the coefficient by its reference Jacobian, apply the flat odd divergence, then divide by the reference Jacobian of the output chart. The ordinary site orbit Jacobian carries the factor $|\det(\operatorname{pr}_{\mathfrak m}a^{-1}da)|$ relative to its value at zero. The odd ghost transformation contributes its reciprocal, in the same oriented local frames. The remaining orbit volume constant is the one from integrating the **probability** orbit variable in Reduction. Equivalently evaluate the frame calculation directly at $n=0$, where the linear ghost determinant in $(\alpha,c_H)$ is one, retaining the site factors $\operatorname{vol}G/\operatorname{vol}H$ from Reduction. In either description the reference density is independent of the odd coordinate $\alpha$. There is no numerical integral over any ghost.

Define the frame projection by evaluating at
$$
                      n=0,\quad \alpha=0,\quad n^*=\alpha^*=0 .
$$
The terms of the divergence in these two coordinate pairs drop out **on the claimed inputs**. The $n^*$ derivative produces $\alpha$ which vanishes after the $n$ derivative. The $\alpha^*$ derivative produces $-\mathcal F$, independent of $\alpha$. All other dependence on $\alpha$ is through $n^*\alpha$ and vanishes in the projection. This uses the absence of transformed quadratic terms in those antifields. It holds also with a cochain independent of these four coordinates. The projected source exponent uses (4), (6), the unchanged rigid laws and the projected quadratic tensor. Thus the frame projection commutes with the density differential here. Evaluation at zero in an arbitrary canonical pair on arbitrary cochains would not have that property.

Now set the remaining **heavy physical** antifields to zero and integrate the heavy coordinates $X,b,\eta_{\lambda,\mathfrak m},\eta_{\psi,T}$ and their algebraic spinors, using the reference Jacobians above. Use unscaled principal physical coordinates to specify light antifields. The odd changes and rescalings of Reduction section 4 can be used afterwards to evaluate the resulting ordinary fiber integrals. Heavy divergence terms integrate to zero by the compactly supported tube cutoffs or by Berezin differentiation. Light derivatives commute with the fiber integrals. Divide by the residual reference volume and by $C_{G,H}^V$. This defines $\mathcal P_R$ and proves the exact middle equality of (1). The argument gives the density statement in honest charts on group links, including the Haar terms. The construction averages invariant data over the original site frames, with a retained formal residual ghost. It does not replace the physical integral by a Faddeev–Popov determinant.

## 4. Limit of the source table

Use the coordinates of Reduction and the scaling of the broken odd slots only for norm estimates. All errors in this section on $\|u,b,X\|\le R^\epsilon$ are $O(R^{-1})$ times fixed polynomials, with the same estimates on the needed fixed derivatives. As in Reduction, choose small $\epsilon$ and use the rapid tail bounds for the complement.

* The central derivative of a scalar in $V_0\Phi$ is of order a polynomial in $u,b,X$. The constant $Rw$ cancels and the leading link variation of $Rw$ lies in $T$. The $Q$ variation of the scalar uses bounded spinor coefficients in the rescaled coordinates. Hence $\omega=O(R^{-1})$ by (2), with polynomial losses, and the correction in (6) is $O(R^{-2})$.
* On the scalar $u$, projection to $W'_{\mathbb C}$ kills the potentially large $\omega Rw$ exactly. The projected central covariant scalar derivative tends to the one in $H$ because $L X$ also projects to zero. Thus both $su$ and the projected $Q\psi$ have precisely their smaller-theory values to the claimed accuracy. A projected fermion central difference tends to its $H$ difference since the two real modules are invariant at $h$.
* On a link, use left velocity. At $U=h$ the differential of the projection (6) of Reduction onto the subgroup coordinate is $\operatorname{pr}_{\mathfrak h}$ on this velocity. At $\exp(X/R)h$ its difference is $O(\|X\|/R)$. Each endpoint in (4) therefore gives the corresponding projected endpoint in the $H$ table. The projected clover for products of $H$ links agrees exactly with the clover for the restricted faithful representation and metric. The $\mathfrak h$ moment is already the exact one in (7) of Reduction. These are the two terms in the unbroken gluino shift.
* For the independent algebraic spinors only the $H$ gauge transformation survives. The principal quadratic-antifield term at vanishing heavy antifields is its literal light restriction because the coordinate maps used here split the real color modules orthogonally. The commuting ghosts, the translation ghosts and their canonical sources have not been rescaled or identified.

Consequently each fixed coefficient of the source exponential restricted in section 3 has the limit $e^{S_H}$ with the indicated error, independent of the heavy coordinates at leading order. The fixed derivatives may be taken in the **light** integration coordinates of Reduction after changing the odd variables inside each integral. For instance a physical principal slot becomes $L'-\chi_{\rm light}+O(R^{-1})$ there. Exponentiating at fixed formal coefficient is a finite polynomial operation. The dominated estimates of Reduction section 5 apply to these coefficients. Tube-cutoff derivatives are supported in the discarded tails, where all inverse coordinate derivatives and rescalings cost at most fixed powers of $R$ after taking smaller tubes. This proves (1).

## 5. Rigid ghosts and the limits of the map

The argument works first with all local $z_x,\tau_x$ and their derivatives. At the rigid restriction use the common four-component commuting section on the box and the single odd translation vector, with their own canonical antifields. Equations (2)–(6) then use these same variables. All covariant differences have the actual endpoint signs. The projected theory still has the nonzero finite-lattice breaking and the exact weighted consistency equation. In particular no vanishing of a supercurrent divergence was used to reduce the gauge group.

Products of residual density derivatives in (1) are interpreted through this chain operation or with separately controlled marked couplings. Integrating the exponential includes all contacts generated by that pushforward. Taking the logarithm before projecting would change the coefficients. We do not infer convergence of every split, potentially divergent microscopic composite simply from (1). The [residual-limit construction](higgs_reduction_limits.md) says which continuum inputs are additionally used.
