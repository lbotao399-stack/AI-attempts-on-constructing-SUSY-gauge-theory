# The matched scalar action has a nonzero weak-coupling denominator

This uses the **actual compact integral**. The one-loop approximation in [Matching](sqcd_matching.md) motivated the choice of two coefficients. It is not an approximation used in the proof of convergence or positivity below.

## 1. Finite prescription and result

Use [Regulator](regulator.md) with $t=0$, no superpotential, $y_\pm=g/\sqrt2$, one common $g>0$, and the optional [filter (1)](sqcd_matching.md#1-what-to-put-in-the-integrand) with either $\alpha=0$ or $\alpha=\alpha_*$. Add (3) of Matching with its stated sign. Assume $C_E=\sum_a H_a^2$ is positive definite on the matter space. This excludes vectors fixed by the identity component, and includes fundamental vectorlike SQCD at **all** $N_f\ge1$ for $SU(N_c)$, $N_c\ge2$, adjoint chirals on a semisimple group, and charged pairs for $U(1)$. The argument also applies to any fixed real $\alpha\ge0$, any fixed real mass coefficient in place of $I_1$, and any strictly positive coefficient in place of $I_2$. For extra neutral fields the same result holds if one also adds a fixed positive multiple of $g^4\|\phi_{\rm neutral}\|^4$ on their whole neutral subspace. That extra interaction would be a separate choice of theory.

Let $Z$ include all physical and auxiliary fermions, and divide the gauge plaquette weights by their values at identity. Let $Z_{\rm abs}$ use the modulus of the **single full Pfaffian**. Fix a finite even four-torus and the stated spin signs. For $J(g)$ of [Tubes section 1](sqcd_tubes.md#1-the-comparison-on-the-lie-algebra), $d=\dim G$ and $n=\dim_\mathbb C E$, the following hold.

1. Every coefficient of polynomial physical and auxiliary sources is absolutely integrable at every $g>0$. $Z$ is real, is strictly positive for all sufficiently small $g$ on this box, and has at most finitely many zeros on the entire positive $g$ axis.
2. For some $\eta>0$, as $g\downarrow0$,
$$
 \boxed{\quad Z\asymp g^{3(V-1)d-2n}J(g),\qquad
                1\le Z_{\rm abs}/Z\le1+C g^\eta .\quad}             \tag{1}
$$
   The power in the error and constants can depend on the box and model. The unsigned and signed normalized measures on the links and squarks differ in total variation by $O(g^{\eta/2})$.
3. With $v_x=g\phi_x$, every fixed moment in $v$, in the link plaquette chord divided by $g$, in $\mathcal D_U v/g$ and in $\mu(v_x)/g$ is bounded at small $g$. This also holds for undivided fermion insertions with those coefficients, divided by the original $Z$ **after integration**. Scaled scalar tails are at most $C e^{-c R^4}$ beyond radius $R\ge1$, allowing any fixed number of these insertions.

This gives, in particular, a finite massless-bare regulator with a definite positive quartic coefficient and a matched one-loop scalar mass. It does not give a bound uniform on a continuum sequence. There is no claim of tightness of the unscaled scalars or of a configuration-wise positive SQCD weight.

## 2. A common Laplace integral

With $Q(v)=2Y(v)Y(v)^\dagger$ put
$$
  P(v)=\sum_x\left[-2I_1\operatorname{tr}Q(v_x)
                            +I_2\operatorname{tr}Q(v_x)^2\right].
$$
This is the complete extra term after rescaling the scalars. The trace is $2v^\dagger C_E v$ at each site, and $\operatorname{tr} Q^2\ge(\operatorname{tr}Q)^2/d$ when $d>0$. Thus $P(v)\ge c\|v\|^4-C$ by the hypothesis and [Matching (7)–(10)](sqcd_matching.md). Include the separate neutral term if specified. Only positive coercivity is required. All scalar and link derivatives of the weighted integrand have the needed decay. This proves the first integrability assertion, including for negative bare mass squared in the original-vertex prescription.

In these variables the full Pfaffian $p(U,v)$ is a polynomial in $v,\bar v$ with bounded smooth coefficients on the closed gauge support, **independent of $g$**. The scaled coefficient of the Yukawa interaction is $1/\sqrt2$. Using [Tubes (5)](sqcd_tubes.md#2-application-to-a-finite-set-of-lattice-variables) one has
$$
       g^{2nV} Z=\int W_c(U)e^{-P(v)}
              e^{-\mathcal S(U,v)/g^2}\, p(U,v)\,dU\,dv .           \tag{2}
$$
Use $d^{2n}v/\pi^n$ per site. The same formula applies to $Z_{\rm abs}$ with $|p|$. Because $\mathcal S\le C'(1+\|v\|^4)$, the right side of (2) is holomorphic in $g^{-2}$ in a half-plane $\operatorname{Re}g^{-2}>-\epsilon$ for some $\epsilon>0$ including the point zero. The smooth gauge collar is independent of $g$. No analytic continuation of a link or overlap projection is involved.

For reality change $v$ to $-\bar v$. Then $\mu$ changes sign, $Q$ is conjugated and the two Yukawa coefficients are conjugated. The real adjoint filter is spin independent. The identities for $\mathrm{spinJ}$ of [Orientation](../measure_and_chiral.md) give a congruence to the conjugate matrix on the spin coordinates, preserving $C$, $P_\pm$ and the order, with determinant one. All other factors of (2) are invariant. The integrated result is therefore real. For a non-invariant insertion there is no implicit real projection.

## 3. Sign on the entire minimum set

If $\mathcal S=0$, the links are flat, $v$ is parallel and $\mu(v)=0$. In fact on a flat, parallel background the Pfaffian is nonnegative even without the last condition.

The four real orthogonal shifts with their spin signs commute within each color space. The matrix of the summed positive-chirality mass, with the spin factor omitted, is complex symmetric on the combined site and color space. Its off-diagonal entry from matter to gluino is $R_\alpha^T Y(v)/\sqrt2$. Since $v$ is parallel, $Y$ intertwines every shift on those spaces. The transpose intertwines in the opposite direction by orthogonality. The filter is real symmetric and commutes with the adjoint shifts by flatness. Therefore the whole symmetric matrix $A$ and its conjugate commute with the combined shifts. This argument does not require choosing a torus containing the holonomies.

Split off the **real** subspace where all four spin shifts are $+1$ (with the antiperiodic seams included). Its orthogonal complement has invertible $D$. On the latter apply the determinant reduction in [Matching (4)](sqcd_matching.md#2-derivation-with-the-actual-half-overlap) on the joint unitary eigenspaces. The two chiralities couple through the free Dirac symbol, whose centered inverse squared is $-4F$. Thus the determinant ratio is the product of determinants of $1+4F A A^\dagger$ with spin multiplicity two. It is positive. The Pfaffian ratio is positive by continuity from zero Yukawa. At zero interaction the reference kinetic Pfaffian relative to $D=1$ on this complement is positive by the usual positive mass interpolation $D_m=m+(1-m)D$ on $0\le m\le1$.

On the split-off subspace $D=0$. Change from $(\eta,X_\eta)$ to $(L_\eta,X_\eta)$ with determinant one. The algebraic block is unchanged and the remaining skew form is $C P_+\otimes A+C P_-\otimes\bar A$ on these columns. Relative to the reference $C\otimes1$ in the same order its Pfaffian is $|\det A|^2$. Indeed each chiral skew spin form has size two, and its Pfaffian on a symmetric color factor is its value on identity times the determinant of that factor, by congruence or polynomial continuation. This includes degenerate $A$ and rectangular Yukawa blocks. The overall reference $D=1$ with the free auxiliary has the prescribed positive orientation. Thus
$$
       p(U,v)\ge0 \ \text{on }\{\mathcal S=0\},\qquad p(1,0)>0 .      \tag{3}
$$
Positivity at the last point uses the physical spin seams. A proof by division by the free fermion determinant on every flat holonomy would not cover the split-off subspace.

## 4. From the minimum set to the signed integral

Write $B_g$ for the bosonic mass in Tubes with the $P$ of (2). By (3), continuity and the small-neighborhood part of [Tubes (6)](sqcd_tubes.md#2-application-to-a-finite-set-of-lattice-variables), the integral with $|p|$ is at least $c B_g$. The polynomial upper bound there gives the reverse inequality. It remains to exclude cancellation at that scale.

We give details of the quantitative compactness argument. On the compact product of the closed gauge support and the scalar unit ball the distance to $\{\mathcal S=0\}$ is bounded by $C\mathcal S^\epsilon$ for some $\epsilon>0$. This is the compact semialgebraic Łojasiewicz inequality. Here one can embed the group by the direct sum of all representations, a real algebraic compact subgroup as explained in [Gauge resolution](gauge_resolution.md). The support closure is semialgebraic by the cap inequalities, and the function (5) of Tubes is polynomial in these coordinates. Alternatively take the maximum distance at $\mathcal S\le t$ on this compact set. Its graph is semialgebraic by elimination, tends to zero by compactness, and a nonzero branch has a positive leading rational power at zero by the one-variable Puiseux theorem. These facts are independent of the flatness order of the smooth collar.

Let $D_0$ bound the total polynomial degree of $p$ and set $s=(1+\|v\|^2)^{-1/2}$, $u=sv$. The function $s^{D_0}p(U,u/s)$ is Lipschitz on that compact set times $0\le s\le1$, by polynomial extension and the uniform overlap gap. On its scaled minimum set it is nonnegative by (3) for every $s$, including zero by continuity, since the parallel and moment conditions are homogeneous. Finally $\mathcal S(U,u)\le\mathcal S(U,v)$. Hence
$$
      0\le |p|-\operatorname{Re}p
         \le C(1+\|v\|)^{D_0}\mathcal S(U,v)^\epsilon .             \tag{4}
$$
Integrate using $t^\epsilon e^{-t/g^2}\le C_\epsilon g^{2\epsilon} e^{-t/(2g^2)}$ and the polynomial comparison in Tubes. This costs at most $C g^{2\epsilon}B_g$ in (2). Combining the bounds proves (1) with $\eta=2\epsilon$. Comparing the normalized measures by $|p-|p||^2=2|p|(|p|-\operatorname{Re}p)$ and Cauchy–Schwarz proves the asserted variation bound. Since the holomorphic function in (2) is nonzero for all large positive $g^{-2}$, its remaining nonnegative real zeros lie in a compact subset of its domain and are finite.

For the source estimates absorb the plaquette, scalar difference and moment powers by decreasing the coefficient of $\mathcal S/g^2$. All fixed fermionic insertions give **minors** of polynomial growth with bounded link coefficients. The tail and polynomial estimates of Tubes give assertion 3. This uses no condition on the rank of the inserted minors and no inverse Pfaffian on any configuration.

## 5. Symmetries and the global ghost

The filter in (1) of Matching intertwines all site gauge transformations. It is real, commutes with spin, and the summed gluino has charge $\Gamma$. Thus the global transformations of [Regulator (9)–(10)](regulator.md#a-finite-axial-identity-including-the-yukawa-interaction) still hold, with their same index test. Since $Q(v)$ uses only the gauge generators and the Hermitian matter product, the quartic and mass terms respect the commuting unitary flavor action. In [Flavor BV](flavor_bv.md) the two derivatives of the Yukawa term with respect to $\eta$ and $X_\eta$ still coincide. The new potential contains neither. The fermionic contact Hessian and the global flavor master identity under its hypotheses therefore persist. The local R equation has an additional insertion from the commutator with the local multiplier. For instance for the positive gluino charge function $\alpha_x$ use
$$
     [R_{\alpha_*},\alpha]
       =\alpha_*\{K_{\rm ad}[K_{\rm ad},\alpha]+[K_{\rm ad},\alpha]K_{\rm ad}\}.
$$
Each single commutator has exactly one endpoint difference with the prescribed transport, so this change of the current has range two. The measure anomaly and its index improvement are unchanged.

For the rigid SUSY ghost keep the **same** finite lift of [Matter BV (7)–(8)](matter_bv.md#4-pullback-to-the-interacting-lattice) and [the R extension](rigid_extension.md). In its first row include $-Q_{\rm susy}\sum\delta V_\alpha$ in the positive-exponent variation. In matrix notation the action differential at a site is
$$
      d\,\delta V_\alpha
      =\operatorname{tr}[(-2g^2 I_1\,1+2g^4 I_2 Q)\,dQ],\qquad
      dQ=2(dY\,Y^\dagger+Y\,dY^\dagger).
$$
For each filtered insertion vary both factors,
$$
 d(R_\alpha L_\lambda)=R_\alpha\,dL_\lambda+
             \alpha\{K_{\rm ad}\,dK_{\rm ad}+(dK_{\rm ad})K_{\rm ad}\}L_\lambda,
 \qquad dK_{\rm ad}=-\sum_\nu(dT_\nu+dT_\nu^\dagger).
$$
The action here is the derivative on the underlying real variables extended linearly to the ghost coefficients. Use the same filter in both fermion derivatives of the equation rows, with the transpose when the derivative lands on its input. In the second row the equation derivatives change accordingly. A scalar counterterm does not change those two fermion derivatives. These rules follow by differentiating the actual weighted polynomial. In particular there is no missing determinant derivative at a zero. They give the full changed terms of the finite master **defect**. The one-loop cancellation in (3) of Matching does not remove the other components of that defect.

The [finite checks](check_sqcd_stability.py) exercise resonant and nonresonant flat links, a complex scalar away from the minimum set, and the determinant factors in the tube argument.
