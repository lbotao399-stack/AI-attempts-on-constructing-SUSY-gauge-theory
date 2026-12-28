# A normalized unit-mass vertex on the original summed spinors

[Paired mass (2)](paired_mass.md) makes it possible to remove the modulus of the fifteen-corner determinant at every link without a fixed-space projector in the fermion column. We give a local prescription with exactly the original axial and flavor Jacobians, no input stabilizer and no pin. We then compute the small-mass measure and the surviving zero-mode character. The modification is a nonlinear Yukawa coupling **and an onsite scalar factor**. A different prescription with an ordinary linear Yukawa coupling is given [for a chosen orbit](unit_tuning.md).

## 1. Definition and finite symmetries

Use [Regulator (7)–(8)](regulator.md) with $\mathcal W=0$, $y_+=y_->0$ (in particular $g/\sqrt2$), real orthogonal $W$ and soft mass $t>0$. Denote by $\mathscr B$ the symmetric color matrix with upper right block $y_+Y^+(\phi)$, its transpose in the lower left block and zero diagonal blocks. For a threshold $b\ge1$ put
$$
  r_b(x)=1-f_>(x/b^2)+f_>(x/b^2)x^{-1/2},\qquad x\ge0 ,
$$
where $f_>$ is smooth nondecreasing, zero on $[0,1]$ and one on $[4,\infty)$. Use the constant definition at zero. At each site set
$$
 \begin{split}
       R_b &= r_b(\mathscr B^\dagger\mathscr B),\qquad
       \mathscr B_b=\mathscr B R_b,\qquad
       J_b=(\det R_b)^{-2},\\
       \mathcal Y_b&=\tfrac12 L^T C
                 (P_+\mathscr B_b+P_-\overline{\mathscr B_b})L,
                                \qquad L=\eta+\chi .
 \end{split}                                                       \tag{1}
$$
Use $\prod_x J_b(\phi_x)$ in the density and $\mathcal Y_b$ instead of the old Yukawa exponent. All other factors stay the same. The transpose identity $\mathscr B r_b(\mathscr B^\dagger\mathscr B)=r_b(\mathscr B\mathscr B^\dagger)\mathscr B$ shows symmetry of the new matrix. Its off-diagonal singular values are $\sigma r_b(\sigma^2)$ in terms of the original $\sigma$ of $y_+Y^+$. The multimatrix determinant supplies $\prod_j r_b(\sigma_j^2)^{-4}$ because of the two copies of every nonzero singular value. In particular
$$
        r_b(\sigma^2)\le1,\qquad r_b(\sigma^2)^{-1}\le1+\sigma .
                                                                    \tag{2}
$$
The action is smooth and on site, with polynomial derivative bounds at every fixed order. To see smoothness globally, restrict the spectral calculus to a compact spectral interval locally and differentiate its Fourier integral. Polynomial bounds on growing intervals follow by a smooth truncation above twice the spectral bound, using $r_b$ and its derivatives bounded uniformly for $b\ge1$ on the half line. One may bound the $l$th Fourier moment by the $L^1$ norms of the extension and its first $l+2$ derivatives. The inverse uses (2). The soft Gaussian therefore suffices for the finite integrals and their polynomial sources.

The change is **identically absent**, with all derivatives, when $\|\mathscr B\|< b$. On bounded site fields one may make the unchanged region grow, taking $b=b_s\to\infty$ with $b_s=o(s)$ as $s=t^{-1/2}\to\infty$. A fixed $b$ is also allowed. At large singular value the new mass equals one and the scalar factor restores its fourth power. This normalization prevents losing the original broken-row powers in the flat-direction integral.

If the positive summed column transforms by a unitary $P$ under a gauge, flavor or R transformation of the original Yukawa term, the matrix changes to $\bar P\mathscr B P^\dagger$. Then $R_b$ changes to $P R_b P^\dagger$, $\mathscr B_b$ has the same congruence as $\mathscr B$ and $J_b$ is invariant. The negative chirality is the conjugate. This is true on each site even for a varying symmetry profile. Consequently the action variation and Jacobian in [Axial Ward (3)–(5)](axial_ward.md) are the same insertions, integrated against the new density. Also [Flavor BV (5)](flavor_bv.md#2-exact-weighted-result) holds with this density. The proof there uses only invariance, the unchanged free form and the fact that $J^T\partial_\Psi$ kills every function of the summed column ($J$ here is the difference embedding in Flavor BV). The factor $J_b$ in (1) depends only on scalars. Thus for every subalgebra passing the anomaly test the exact flavor and gauge quantum master equation survives.

For SUSY the prescription uses the weighted differential with the original principal fields. Its variation includes $d\mathscr B_b$ and $d\log J_b=-2\operatorname{Tr}R_b^{-1}dR_b$. The quadratic source differentiates the actual spin action. This has the same general consistency identity by $\Delta^2=0$, and does not give exact lattice SUSY.

## 2. The soft limit, including the possibly complex coefficient

Use $k,m,l,H,\mathcal M_*,\mathcal I,K_\Lambda,p_0$ of [Principal orbits (4)](principal_orbits.md), with $m=\dim W-k$. The following formula uses local sections $q$ with stabilizer $H$ and the character $\Phi_q$ of [Paired mass (5)](paired_mass.md). For continuous invariant link and scaled-root tests $F,a$ as there,
$$
 \begin{split}
  \lim_{t\downarrow0} t^m Z_{t,b}[a F]
  ={}& K_\Lambda p_0^m
       \left(\frac{\operatorname{vol}H}{\operatorname{vol}G}\right)^{l-1}
       \int_{\mathcal M_*} e^{-V\|q\|^2}a(q)\,d{\rm vol}\\[-1mm]
  &\hspace{6mm}\cdot\left[
      \int_{H^l} F(h)\mathcal W_g(h)p_{\mathfrak h}(h)\Phi_q(h)\,dh
                                    \right] .                     \tag{3}
 \end{split}
$$
The bracketed function of $q$ is **inside** the moduli integral. Conjugation and the change of the real identification in (5) of Paired mass preserve this pairing. For the absolute integral replace $\Phi_q$ by $1$. With a connected semisimple $H$ and the common-index collar, (8) of Paired mass removes the phase from (3) for all these tests. There is then a positive leading vacuum coefficient and vanishing relative phase error, and the normalized gauge law is the ordinary **pure** $H$ one. There is no power of $\widetilde p_0$ in (3). For more general $H$ the absolute leading constant is strictly positive. A nonzero signed leading coefficient follows at least for sufficiently small $g$ at fixed box as explained in section 4.

The limit also retains the unbroken spinor insertions with the phase kept inside their unintegrated expression, the light Gaussian scalar differences of Principal filter and the ordinary **summed** free normal spinors with their chiral frames. In particular one cannot use (8) of Paired mass to eliminate the phase after a zero-mode insertion. For split principal and algebraic matter rows use [the split calculation](unit_spinors.md).

## 3. Proof of (3)

**Domination including singular strata.** At a site in $(L,\chi)$ variables use a singular value decomposition of the original Yukawa row matrix, acting on the gluino summed column by the unitary row change on the positive chirality and its conjugate on the negative. This is an estimate only. Divide each resulting summed gluino coordinate by $1+\sigma_j r_b(\sigma_j^2)$ in both chiralities. In these coordinates every entry of the spin form and of bounded insertion rows stays bounded. Indeed the only possible large entries were the Yukawa rows. With the factor $J_b$, the Berezinian cost at a site is exactly
$$
       \prod_j \big(r_b(\sigma_j^2)^{-1}+\sigma_j\big)^4
                            \ \le\ C\prod_j(1+\sigma_j)^4 .          \tag{4}
$$
No smooth dependence of the singular axes is used. To compare the last product with [Small mass (6)](higgs_limit.md#3-a-bound-that-keeps-the-broken-fermion-powers), use the **real** singular basis of $X\mapsto Xv$ at the tree root $v$. The row norms of $y_+Y^+(v)$ in that basis are $y_+\sigma_j^{\rm real}(v)$. Hadamard's inequality on $I+y_+^2 Y^+(Y^+)^\dagger$ bounds $\prod_j(1+\sigma_j)$ by $C B(v)$ there, with $B(v)$ of that note. At $v+\delta_x$ add $C|\delta_x|$ to each row norm. Thus (4) over the box is bounded by $C(1+\|\delta\|)^d B(v)^{4V}$ for some fixed power $d$. This is the bound needed for the uniform root moment estimate, Gaussian tails and exclusion of the singular strata. In particular the factor in (1) has not spoiled the pole order.

**Limit in a principal patch.** Use the coordinates of [Principal BV (4)](principal_bv.md#3-actual-scalar-frames-gauge-ghosts-and-the-bv-differential). In the splitting of the real gluino colors into $\mathfrak m$ and $\mathfrak h$, and with chiral matter columns $(S_q,U_N)$, the original upper-right matrix has form
$$
    Y_{\rm full}
      =\begin{pmatrix}
            -i s y_+ B_q+O(1)&O(1)\\
              O(1)&0
        \end{pmatrix}.                                               \tag{5}
$$
Use bounded chart variables first. The zero is exact since $H$ fixes the normal. Projection of an $H$ row onto the tangent is even $O(s^{-1})$ in these frames. The small singular values are $O(1/s)$ by eliminating the off-diagonal blocks with bounded near-identity row and column operations, leaving an $O(1/s)$ Schur complement. The large singular values are bounded below by $c s$. Thus eventually $r_b$ is the reciprocal on the entire large cluster and one on the small cluster, even if $b=b_s=o(s)$. Functional calculus on the separated spectrum of $s^{-2}Y_{\rm full}^\dagger Y_{\rm full}$ gives
$$
   (\mathscr B_b)_{\lambda\psi}\ \longrightarrow\
                      \begin{pmatrix} -i S_q^\dagger\\0\end{pmatrix},
          \qquad s^{-4k}J_b\ \longrightarrow\
                                       y_+^{4k} D_q^4 .             \tag{6}
$$
The rightmost matrix in (6) for the Yukawa row is in the original matter frame. The scalar convergence follows by taking the product of the squared large eigenvalues of $s^{-2}Y_{\rm full}^\dagger Y_{\rm full}$. For derivatives the small part is $Y_{\rm full}$ times the complementary spectral projection. After division by $s$ this is a smooth function of $1/s$ on the separated spectral neighborhood. Its constant and first-order terms vanish by the small-singular-value estimate, identically in the patch. It therefore has the required $O(s^{-1})$ bound **without** division, with derivatives. This proof does not differentiate a degenerate list of individual singular vectors.

There is no division of a physical odd coordinate in the evaluation of (6). The large scalar factor replaces the powers formerly supplied by fermion saturation. At the limiting $H$ links the finite heavy matrix is now exactly the unit pair of Paired mass. Its coefficient including the fixed-space complement is $\Phi_q(h)p_0^m$ by (6) there. The unbroken gluino is untouched. The bosonic powers and Gaussian integrals are those of [Principal BV section 4](principal_bv.md#4-the-limiting-source-and-measure), with (6) here in place of the saturated coefficient. This proves (3), its absolute version and the assertion for the indicated sources. The uniform estimate (4) allows exhaustion of the principal patches. The power and the normalization of the scalar cone are unchanged.

## 4. Nonvanishing and scope

For an arbitrary compact stabilizer, choose a fixed sufficiently small neighborhood of the flat $H$ links on which every plaquette has the simultaneous logarithm and each real isotypic summand has index zero. This is possible even without the common-index theorem by compactness at a fixed cutoff. At a flat link the commuting unitary shifts give the free spin symbol with holonomy shifts. The chiral trace is zero also at a zero momentum, where both chiralities occur. Local constancy and a finite real decomposition suffice. The trace argument of Paired mass now gives $\Phi_q=1$ there for every $q$. Outside that neighborhood the sum of the Wilson plaquette deficits for the restricted faithful module has a strictly positive minimum. After removing the common value of the maximal Wilson exponential, this outside contribution in absolute value is $O(e^{-c/g^2})$ by compactness and the Pfaffian bound. The inside contribution is nonnegative, and a ball of radius proportional to $g$ on all links about identity gives at least a positive constant times $g^{4V\dim H}$ by smoothness and the AP gap. Use counting volume on isolated components. The common positive prefactors, including the Yukawa powers, do not enter this comparison. Thus the real part of (3) for the empty test is strictly positive at sufficiently small $g$ for each fixed box. We do not use a uniform crossover coupling in this argument.

The prescription preserves the original infinitesimal gauge and flavor identities and the small-field action. Its large-field physics is a deliberate choice. For a simple stabilizer the gauge marginal in (3) is sufficient for physical link observables, but the phase on other source components can still matter. [The real-orbit tuning](unit_tuning.md) avoids that issue for all unbroken-source rows at the cost of selecting a real orbit and tuning the Yukawa parameter independently of the gauge coupling. [The Cartan calculation](cartan_phase.md) shows how (7) of Paired mass is detected by quantized flux.
