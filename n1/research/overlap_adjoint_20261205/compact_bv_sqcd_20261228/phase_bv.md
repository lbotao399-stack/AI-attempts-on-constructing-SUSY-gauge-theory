# Removing the heavy phase with the global SUSY ghost

The [unit-mass prescription](unit_mass.md) cancels the magnitude of the broken determinant. Its phase is essential on sectors with gluino insertions. We turn it into an angle on the measured fields, give the accompanying transition on the **same** commuting supersymmetry ghost for the neutral and gauge sectors, and keep the source corrections for unsummed fields. This is a finite-lattice result after the soft limit. A [conditional interacting application](phase_continuum.md) follows separately.

## 1. The angle and its branches

Take a connected simply connected compact simple principal stabilizer $H$ and the simultaneous-index hypothesis on its restricted links. Use the unpinned principal quotient of [Principal orbits](principal_orbits.md) and a smooth modulus section $q$ with stabilizer $H$. In this note put
$$
      m=\dim W-\dim(G/H),\qquad n_H=2h_H^\vee,\qquad
             \kappa(h)=\nu_{\mathfrak h}(h)/n_H\in\mathbb Z .
$$
Resolve $W_{\mathbb C}|_H=\bigoplus_\lambda R_\lambda\otimes M_\lambda$ into complex irreducibles with multiplicity spaces. For the $H$ intertwiner $U_q=R(S_q,U_N)^\dagger$ of [Paired mass (5)](paired_mass.md) write $U_{q,\lambda}$ for its action on $M_\lambda$. Let $t_\lambda$ be the Dynkin index relative to the basic integral form so $t_{\rm ad}=n_H$. Equivalently use the ratio of the invariant quadratic traces times $n_H$. These coefficients are integers, for example by restricting to a long-root $SU(2)$ of basic degree one and summing the integer indices of its spin representations, $\binom{k+2}{3}$ for highest weight $k$. Then
$$
 \begin{split}
   e^{i\vartheta(q)}&=\prod_\lambda(\det U_{q,\lambda})^{t_\lambda},\\
        \Phi_q(h)&=e^{i\vartheta(q)\kappa(h)}
                 =e^{i\alpha(q)\nu_{\mathfrak h}(h)},\qquad
                          n_H\alpha=\vartheta\pmod {2\pi}.         \tag{1}
 \end{split}
$$
Indeed [Common index](common_index.md) gives $\nu_\lambda=t_\lambda\kappa$ on the admitted links, and the determinant on the zero spaces in Paired mass (4) uses exactly these differences of dimensions. The trivial representation contributes zero. A change of real identification contributes one by the quaternionic zero-space argument there, using a unit-index smooth sample to evaluate the first line if necessary. The normal completion is in the trivial summand. The same character is unchanged by a normalizer transition, since it permutes the types preserving the trace indices and conjugates the relevant identifications up to real intertwiners. The first line is therefore intrinsic and smooth. One can choose $U_N$ radially constant and $S_q$ already has that property. In particular $\vartheta$ is unchanged by positive rescaling of $q$.

For $SU(N)$ with $f\le N-2$ defining pairs, $H=SU(N-f)$,
$$
       e^{i\vartheta(q)}=\frac{|\det M|}{\det M},
           \qquad M=\widetilde Q Q,\qquad n_H=2(N-f)               \tag{2}
$$
by [Meson angle (1)](sqcd_phase.md). Along $M=\operatorname{diag}(e^{i t},1,\ldots,1)$ with $0\le t\le2\pi$ a continuous $\alpha$ changes by $-2\pi/n_H$. Thus even in this basic example a single-valued continuous rotation on the quotient is in general impossible. The exponential in (1) needs no such choice.

## 2. The residual source at fixed sum

Use the normalized vertex of Unit mass with $b_s=o(s)$ as there, $s=t^{-1/2}$ for the soft parameter $t$. There are two source choices:

* the original split-spinor choice, whose residual measure and source are [Unit spinors section 3](unit_spinors.md#3-exact-source-transfer-and-its-limitation) with [Principal BV (1)–(3)](principal_bv.md),
* the measured choice of [Summed BV section 2](summed_bv.md#2-a-summed-supersymmetry-source), using $L$ for the SUSY and translation rows.

For the second, retain only the unbroken $\ell_H=L_{\lambda,\mathfrak h}$ and the projected neutral $\ell_0=V_N L_\psi$ in the site frames of Principal BV. Use $v_x$ for the neutral scalars rooted at zero there. After the same projection and integrations the density is exactly the limiting expression (1) of Principal BV with the replacements
$$
   A(h)\rho_{H,\rm pure}\ \longmapsto\
                   \Phi_q(h)\mathcal W_g(h)\mathcal B_{D_{\mathfrak h}(h)}(\ell_H),
       \qquad
   p_0^m\mathcal G_q\ \longmapsto\
                   \mathcal B_{D_0^{\oplus m}}(\ell_0).             \tag{3}
$$
All other scalar, gauge and modulus factors and reference volumes are unchanged. In particular the second replacement includes the free Pfaffian, and the first is undivided at an unbroken zero mode. Write $\rho_\alpha$ for this residual density and $\rho_{\rm ref}$ for the one with $\Phi=1$. Write $S^\Sigma_*$ for the residual lift given by the unbroken gauge action and the measured prescription in both blocks. The scalar row is the difference $f_{\sigma,x}-f_{\sigma,0}$ of (2) of Principal BV with $p$ replaced by $\ell_0$. Use the quadratic terms on the two measured spinor antifields once, and the same $z,\tau$ on both sectors. The modulus has zero velocity. The source is independent of the choice of $\alpha$.

For clarity, the fixed-chart estimate (3) of Principal BV holds for this second prescription with (3) here, including its fixed residual derivatives and weighted BV comparison. To verify it, before changing the gauge frames one may still use the full pair of spin coordinates. Choose the lift of $Q,P_\tau$ to give $L$ the prescribed spin velocity, for example by putting the entire spin displacement on the principal coordinate. Use the same original spin quadratic term and take cotangent restriction at fixed sum. Now the frame change (5)–(7) of Principal BV depends on the sum through $V_0\phi$. Its derivatives with respect to principal spinors still annihilate $M_{\psi,x}$ by $z_x^TCP_\sigma M_{\psi,x}=0$. After restriction the quadratic form projects by $U_N^\dagger U_N=1$ and the original unbroken orthogonal projection. The frame derivatives and modulus velocities still cost $O(s^{-1})$ with polynomial losses as in Unit spinors, since at unit mass there is **no growing spinor rescaling**. Bond, moment and Jacobian estimates are unchanged. Leading projection gives the stated spin and scalar velocities, using the vanishing of the unbroken moment on the slice and the normal projection of the central difference. Integrating the complementary spin coordinates at zero duals now amounts to the sum marginal of Unit spinors. Its covariance for the free fixed normal sum is precisely $K_0^{-1}C^{-1}$ there, $K_0=D_0/(1-D_0)$, agreeing with [Summed density (1)](summed_density.md) with free determinant $p_0^m$. The unbroken sum is (1) there directly. All integrations in these extra odd coordinates are finite coefficient operations at fixed lattice. The remaining bounds and the chain identity follow from the same compact-patch and tail estimates as in [Unit spinors](unit_spinors.md) and (2) of Summed BV. This proves the comparison for the measured lift; no unmarked principal expectation was identified with a measured one.

## 3. Canonical rotation of the residual weighted identity

In a patch choose a real branch $\alpha$ of (1). Pull **old** coordinates back to the displayed new ones by
$$
 \begin{array}{c|c}
       \text{coordinate}&\text{old value}\\ \hline
       \ell_H&e^{i\alpha\Gamma}\ell_H\\
       \ell_0&e^{-i\alpha\Gamma}\ell_0\\
       z&e^{i\alpha\Gamma} z\\
       q,h,v,c_H,\tau&\text{unchanged}.
 \end{array}                                                       \tag{4}
$$
The ghost is rotated just once. The neutral scalar has R charge zero, so the two opposite spin charges are required. Use the same rotation for all profiles if present. Take the cotangent lift, denoted together with (4) by $\mathscr V_\alpha$. For a rotated coordinate $x$ with matrix $R_x(q)$ its old dual is the new dual times $R_x^{-1}$ in row order. The old modulus dual in direction $i$ is
$$
          q_i^*-\sum_x x^* R_x^{-1}(\partial_i R_x)x .
$$
This is also determined by preservation of the linear velocity Hamiltonian of [BV (2)](bv.md) under the coordinate change. Omitting this correction would change cochains with a modulus antifield.

The base Berezinian is one, by the vanishing trace of $\Gamma$ in each rotated coordinate and triangularity in the modulus. Thus this cotangent lift intertwines $\Delta_*$ for the residual reference volumes. By (3) of Summed BV, the phase from the unbroken fermion polynomial is $e^{-i\alpha\nu_{\mathfrak h}}$, exactly canceling (1); the neutral index is zero. Equation (4) of Summed BV gives invariance of the full residual source, including the $z$-dependent quadratic terms and $s\tau$. The dependence on the modulus contributes no additional term to $S^\Sigma_*$ since its modulus velocity is zero. Thus
$$
 \boxed{\begin{split}
    \mathscr V_\alpha^*(\rho_\alpha e^{S^\Sigma_*})
                   &=\rho_{\rm ref} e^{S^\Sigma_*},\\
    \mathscr V_\alpha^*\Delta_*(A\rho_\alpha e^{S^\Sigma_*})
                   &=\Delta_*\big((\mathscr V_\alpha^*A)
                                          \rho_{\rm ref} e^{S^\Sigma_*}\big).
 \end{split}}                                                     \tag{5}
$$
Here $A$ is any residual test cochain. This includes insertions of unbroken spinors in **all** index sectors. For ordinary field tests with fixed old ghost arguments the right side uses $z_{\rm new}=e^{-i\alpha\Gamma}z_{\rm old}$. The inverse sign in this evaluation differs from the sign of the coordinate pullback.

## 4. Original split contacts

There is a direct comparison with the first source choice of section 2. On the unbroken gluino use [Summed BV (6)–(9)](summed_bv.md) without any change. On the normal spinor the projected principal and auxiliary rows are $p,\xi$, with sum $\ell_0=p+\xi$. Use $B,J_N,F_1$ of [Unit spinors (1)–(3)](unit_spinors.md), and write
$$
                  R_{01}=-B C^{-1},\qquad
                  R_{11}=(-B+J_N F_1)C^{-1}.
$$
With independent odd sources $j^Tp+b^T\xi$ on the residual pair and $\lambda$ the odd coefficient of $p$ in the **original** rigid source after cotangent restriction at fixed sum, put $k=b-j-\lambda$. Relative to the measured source exponential replace the factor $\mathcal B_{D_0^{\oplus m}}(\ell_0)$ in (3) by
$$
       \exp(j^T\ell_0+\tfrac12 k^T R_{11}k)\,
                 \mathcal B_{D_0^{\oplus m}}(\ell_0-R_{01}k).        \tag{6}
$$
Here $\lambda$ includes the translation and root-difference terms. It is a source coefficient, distinct from the gluino field. To prove (6) test the $\ell_0$ polynomial against an additional $e^{a^T\ell_0}$. The inverse skew matrix of Unit spinors gives the cross term $a^T R_{01}k$ and quadratic term $k^T R_{11} k/2$ in addition to the free normal sum characteristic. Translation by $R_{01} k$ in that free polynomial gives precisely this cross term. The same argument applies after adding $j$ to $a$. All coefficients are recovered because exterior Fourier pairing is nondegenerate. At $B=1,J_N=0$ the formula is (9) of Summed BV. At complex moduli replacing $B$ by one in (6) would in general be wrong.

Thus both comparison operators have the translation and multiplication form in (7) of Summed BV with the stated replacements. Apply (8) there, including the commutator on the **product** of operators, then (5) of the present note. Equivalently pull the entire corrected density back by (4) before applying $\Delta_*$. In this last procedure the shifted arguments and contact multipliers must be pulled back as well. A coefficient containing eliminated spinor antifields is marked before the corresponding restriction. This comparison retains the split rows and their modulus derivatives. It does not identify an untransformed principal spinor with a rotating summed one.

## 5. Transition functions

On two angle charts lifts can differ by $\beta=2\pi k/n_H$. The two maps (4) therefore differ by the exact discrete R symmetry of the phase-free measured density, sources and defect. The extra modulus derivative vanishes for this constant transition. These actions satisfy the cocycle condition since full turns of $2\pi$ act trivially on the summed coordinates and ghosts. One may describe the two handed parts of $z$ in the phase-free frames as belonging to dual flat lines. More explicitly, changing $\alpha$ to $\alpha+\beta$ changes the **new** coordinates of a fixed old spinor by $e^{-i\beta\Gamma}$ for the gluino and the ghost, and by the inverse for the neutral spinor. The current square $2z^T C\gamma_\mu z$ is single-valued. There is no global logarithm or integral over a ghost zero mode in this construction.

For example a word of summed unbroken letters of integer chirality charge $c$ and no spinor sources acquires $e^{ic\alpha}$ in the phase-free integral. It is zero unless $c\in n_H\mathbb Z$ by the discrete action. At $c=n_H$ the surviving factor is $e^{i\vartheta}$, as in (1). For (2) the phase of a single meson determinant cancels it. This is the nonzero-sector case in which replacing $\Phi_q$ by one based on the vacuum alone would lose the answer.

[Checks](check_phase_bv.py) test both rotation directions, the branch transition and the finite split-source formula. No continuum assumption was needed in (1)–(6).
