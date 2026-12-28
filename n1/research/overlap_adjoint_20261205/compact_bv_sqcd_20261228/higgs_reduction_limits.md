# Residual gauge theories, fifteen extra corners and selected continuum limits

Use [Higgs reduction](higgs_reduction.md) and [its source version](higgs_reduction_bv.md). There are two useful orders of the subsequent limits. One gives free four-dimensional local fields with charged matter before singlet projection, even with the **original** summed Yukawa. The other retains the conditional interacting pure-gauge sector when the normal matter is neutral. The second statement uses the changed high-field column.

## 1. The residual modules

For the following table write $\mathbb F^d$ for the defining module over the indicated real division algebra. Regard all columns initially as **real** representations. Choose $w$ given by $p$ orthonormal columns and $f-p$ zero columns, with $p\ge1$ and $p\le \min(d,f)$. The smaller module $W'$ is the direct sum of $s$ real singlets and $f-p$ copies of the residual column in the table. Each real singlet gives a full neutral chiral multiplet after complexification in the action.

| Large group and $f$ columns | Stabilizer $H$ | Residual column | $s$ |
|---|---|---|---:|
| $SU(d)$, complex, $p<d$ | $SU(d-p)$ | $\mathbb C^{d-p}$ | $p^2+2p(f-p)$ |
| $U(d)$, complex | $U(d-p)$ | $\mathbb C^{d-p}$ | $p^2+2p(f-p)$ |
| $SO(d)$ or $O(d)$, real | $SO(d-p)$ or $O(d-p)$ | $\mathbb R^{d-p}$ | $p(p+1)/2+p(f-p)$ |
| $Sp(d)$, quaternionic, complex defining dimension $2d$ | $Sp(d-p)$ | $\mathbb H^{d-p}$ | $p(2p-1)+4p(f-p)$ |

Here zero-size groups are trivial and zero-size columns are absent. For $SU(d)$ with $p=d$ use the trivial group and $s=d^2+1+2d(f-d)$. For the spin cover with real vector matter use the full inverse image of the displayed $SO$ stabilizer, retaining the kernel of the cover even for trivial projected stabilizer.

To verify the table, break the first $p$ columns after row $p$. Their orbit tangent has arbitrary lower block and a skew-adjoint upper block. In the special unitary case a complementary diagonal entry absorbs the trace if $p<d$. Orthogonality therefore leaves a Hermitian upper block, with real dimension $p(p+1)/2,\ p^2,\ p(2p-1)$ for $\mathbb R,\mathbb C,\mathbb H$. At $p=d$ the missing imaginary scalar in the special unitary tangent adds one. The remaining columns are unrestricted, and their upper $p$ rows are fixed by $H$. This proves the dimension and action assertions. For example $SU(5)$ with three flavors and $p=2$ gives $SU(3)$ with one flavor and eight neutral chiral fields. At $p=f=3$ the same ultraviolet content gives $SU(2)$ and nine neutral chiral fields.

For one adjoint of a connected compact group choose $w$ in a maximal torus algebra. The stabilizer is the centralizer of $w$ and the real normal is its Lie algebra, by skew-adjointness of $\operatorname{ad}w$. Thus the residual matter is one adjoint of the centralizer. At a regular $w$ the whole field content is a torus vector and an equal number of neutral chiral fields. This argument applies also to exceptional groups and retains the global form of the centralizer.

## 2. Why the original vertex still has a useful light limit

We compute the low-angle behavior of (11) of Reduction in the flat holonomies of [Localization](localization.md). For a character of $\mathfrak m_{\mathbb C}$ let $\vartheta$ denote the shifted spin angle, with trivial case $\vartheta_*$. Use the free $s(p)$ and the shifted grid $\mathcal P_\vartheta$ of [Holonomy section 1](holonomy.md). Write $R_s$ for the ratio of its full products to the trivial one. The corresponding ratio for **one** complementary Pfaffian, per character, uses $1-s(p)$. Call it $R_{1-s}$. On the momentum torus
$$
   1-s(p)=q(p)\prod_{\substack{e\in\{0,1\}^4\\ e\ne0}}
                                          s(p-\pi e) ,             \tag{1}
$$
where $q$ is strictly positive and real analytic.

Indeed the only zeros of the left side are the fifteen displayed corners. Near a nonzero corner $p_0$, its Wilson real part $b$ is strictly positive. In the notation of Holonomy, $1-s=\sum_\mu\sin^2p_\mu/[2w(w+b)]$. At $p-p_0$ the removed factor is $\sum_\mu\sin^2p_\mu/[2w'(w'-b')]$, with $b'<0$. This cancels the common numerator analytically, including in directions where separate quadratic approximations would be insufficient. Every other factor is nonzero there. This proves (1) with a positive lower bound on the compact torus.

For even $N$ each $\pi e$ translates the grid into itself. The difference of the two sums of $\log q$ at shifted and trivial angles is $O(N^4 e^{-cN})$, uniformly by the absolutely summable analytic Fourier coefficients, since all nonconstant surviving frequencies are multiples of $N$. Thus, including zero angles by continuity,
$$
   R_{1-s}(\vartheta)=e^{O(N^4 e^{-cN})}R_s(\vartheta)^{15},
   \qquad R_{1-s}(\vartheta)^2\asymp\|\vartheta\|^{60}.             \tag{2}
$$
The exponent 60 is for the **squared** factor per character. For the real Pfaffian use all conjugate characters together, taking the nonnegative root as in Holonomy. There is no orientation choice on an isolated complex weight.

**Unconditional selected limit.** Start at fixed side and coupling with (2) of Reduction and either (3) there or the original Yukawa $B=1$. Use boundary observables of the light variables in the slice, with their $H$ transports. Take the side $N$, spacing $a=\ell/\sqrt N$, $t=N^{-2}$ and $y_\pm=g_N/\sqrt2$ of [Singlets (1)](singlets.md). There are choices of $g_N\to0$, $R_N\to\infty$ for which the light correlations on the full test class there converge to the free $H$-singlet massless vector and $W'$ chiral multiplets. The normalized gauge and matter covariance formulas are exactly Singlets (2), with $H,W'$. The AP prescription, spinor scaling, path and Wick prescriptions are as in that theorem. The [free local charge construction](free_matter.md) applies to this limit.

Here is the selection argument for both choices. At fixed $N$ take the residual theory, including (11) of Reduction if appropriate. In the weak coupling limit this is a bounded continuous link spectator on the support in Localization (2), positive on a neighborhood of trivial links. It therefore preserves the leading power, the logarithmic exponent and positivity of the leading normalization. The restricted collar is smooth and positive at identity. After normalization by its value there it tends to one in the dominant charts, which is the only additional change in that argument. In the flat average divide the spectator by its trivial value for that $N$. Its new weight is bounded uniformly above by (2), and below by a positive constant on a fixed small holonomy neighborhood of identity. The latter has uniformly positive relative volume as proved in Holonomy. The spin and scalar **undivided** image estimates of Holonomy remain valid after this multiplication. No propagator of the fifteen-corner block is used. Thus the same comparison with the infinite-space Gaussian gives the same light limit. This argument would not license inserting arbitrary marked fields of that block.

Use the finite-box choices in Singlets, including the common denominator bound and the accuracy on the first growing finite test sets, to select $g_N$. Now apply Reduction at that fixed $N,g_N,t$ to select $R_N$ for the same accuracy on these sets. All enlargements and rescalings at a given $N$ are finite. One may meet the two prescriptions simultaneously for the two vertices by taking the smaller weak coupling threshold before selecting the larger required radius. This proves the assertion. It does not say that the finite-cutoff density or the background holonomy laws coincide.

## 3. A conditional interacting sector with massless matter

Assume $H$ is compact simply connected simple and acts trivially on all of $W'$. For the unitary examples this includes $SU(d)$ with $p=f\le d-2$. Write $m=\dim_{\mathbb R}W'$. Use (3) of Reduction. The complete residual integral **at each cutoff** factors into pure $H$ SYM and $m$ independent neutral chiral fields. Its gauge weight is
$$
        w_G(h)\exp\!\left[(2/g^2)\operatorname{Re}
                                             \operatorname{tr}_{L_G}h\right].
$$
Use $L_H=L_G|_H$ with the whole inherited metric. Trivial summands of $L_H$ add only an empty plaquette constant before the vacuum division. In particular for the usual defining $SU(d)$ representation the norm on the smaller algebra agrees with its defining normalization.

Apply the conditional simple-group construction beginning at [Start](simple_start.md) under its November and repository hypotheses, with the simultaneous cap chosen small enough for both the large and small representations. For precision about this use of the restricted weight, restriction preserves positive type and nonnegativity. The identity germ is smooth and even, the quadratic coefficient on the simple algebra is scalar and the remainder after the shift (4) of Start is $O(|X|^4)$ with the corresponding derivative bounds. The maximum at one, the compact support in the needed plaquette ball and the flag estimate of Start section 4 are preserved. Centrality and inversion imply Chevalley invariance on $H$. The collar lemma for repeated derivatives passes by restriction. The $H$ adjoint is a summand in the large adjoint, and any smaller required repair radius can be imposed when choosing the initial simultaneous cap. There is no substitution of a factorized gauge law on the large group. The hypotheses and conditional status of the scale, vacuum, Ward and reconstruction estimates in that route remain in force.

Let $a_j\to0$ and $\ell_j=n_j a_j\to\infty$ be a common sequence of that construction and choose $t_j=n_j^{-2}$ in (2) of Reduction. Then the neutral block has ordinary massless scalar and spinor limits, with scalar scaled by $a_j^{-1}$ and spinor by $1/(\sqrt2 a_j^{3/2})$. Indeed the scalar physical mass is $1/\ell_j$ and the constant scalar mode has point covariance $\ell_j^{-2}$. The differentiated image estimates in Holonomy (3) hold with $L=\ell_j$. Their derivation uses the side $n_j$, mass $1/n_j$ in lattice units and rescaling by the actual spacing, without requiring a power relation between $a_j$ and $n_j$. The infinite-volume symbol argument of Singlets section 3 and separated Wick comparison therefore apply.

At each fixed cutoff in this sequence the pure denominator is nonzero and the neutral denominator is strictly positive. Choose $R_j$ by (5) of Reduction and (1) of Higgs BV, after specifying the actual renormalized pure tests and neutral fields. The resulting four-space sector is the graded tensor product
$$
                   \mathcal H_{\rm pure,H}\ \widehat\otimes\
                                  \mathcal F_{\rm chiral}^{(m)} .    \tag{3}
$$
The expectations on products of separate labels factor. In particular the pure [running diagnostic](simple_running.md) is preserved. This is a conditional way to obtain an interacting color sector from the larger theory while retaining neutral chiral fields. There is **no interacting charged matter in (3)**.

More explicitly, choose at step $j$ accuracy $2^{-j}$ times the actual empty denominator for each required source coefficient, with the factor (4) of Reduction removed. Include the desired smearing and renormalization constants in the finite linear combinations before imposing this tolerance. At any fixed label order a finite lattice gives finitely many placements and components. One can divide the tolerance by the sum of the absolute placement coefficients and pass all bounded tests of those arrays at once, then exhaust the orders. This includes the approximating mixed tests below. No uniform lower bound as $j$ varies is required from the large-orbit argument. This is a selection of radii, not a rate for a given physical vacuum expectation value.

Supercharges in the common normalization are the graded sums of [the pure charges](simple_charges.md) and [the free chiral charges](free_matter.md), rescaled on each factor as in [Connected groups section 5](connected_groups.md). They square to the sum of translations. The mixed-point and mixed-contact arguments of [Mixed fields](mixed_fields.md), [Extension](mixed_extension.md) and [Mixed BV](mixed_bv.md) use the free Wick bounds, which hold for these chiral letters as well. For the scalar without a derivative the IR integral of its annihilation estimate uses $d^3p/|p|^2$ near zero, finite in three dimensions. Neutral fermions have the standard CAR estimate. Thus one may in particular realize the mixed products by the same separated approximations, and use the common spin and translation ghosts on them. The finite lift of Higgs BV concerns the actual microscopic source exponential, including its breaking. The limiting physical source statement uses the renormalized contact choices and assumptions of those separate proofs.

This example retains a nonabelian interacting subsector under the specified prior estimates. It neither proves an interacting continuum SQCD with light fundamental charges nor identifies the unmodified large-orbit weight (11) with the pure interacting vacuum.
