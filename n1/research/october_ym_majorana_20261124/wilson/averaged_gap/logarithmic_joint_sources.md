# Original joint Majorana sources at logarithmic running

Use the tori, fixed October patches, stiffnesses and vanishing bare masses of the [unconditional joint-sign theorem](logarithmic_joint_sign.md). Write $A=C_{01}\mathcal L$ for the original charged skew matrix. Divide its Pfaffian and all Grassmann coefficients by the same nonzero charge-form Pfaffian. Denote the absolute normalized Pfaffian by $F_0$ and the comass of the full alternating coefficient of $2k$ fixed source rows by $F_k$. The comass is the supremum of its absolute value on orthonormal $2k$-frames of the joint fine and intermediate space. Use the Berezin coefficient convention, so each coordinate is a signed complementary Pfaffian. Write $d\nu$ for the Wilson and October gauge factors before fermion insertion, with the final links integrated.

Fix $d>0$. There are constants $\alpha_R>0$ and $\varepsilon_N=C_R N^{-d}$ such that, simultaneously in every allowed source order and all sufficiently large $N$,
$$
\frac{\int F_k\,d\nu}{\int \operatorname{Pf}(A)/\operatorname{Pf}(C_{01})\,d\nu}
\ \le\
\frac{(2/\alpha_R)^k}{(1-\varepsilon_N)(1-2\varepsilon_N)} .
$$
Here $R$ and the mass threshold for the onset of the estimate may depend on $d$. For a uniform exponential bound in $k$ it suffices to fix one $d>0$ once.

**Proof.** In each coordinate of the source tensor delete its selected physical slots from the [augmented skew matrix](joint_pfaffian_boxes.md#degree-of-the-full-joint-pfaffian-in-one-link), retaining the auxiliary slots. The auxiliary Schur identity gives exactly the corresponding complementary Pfaffian with the same constant auxiliary charge factor. In any one matching, the number of variable-link factors can only decrease after the deletion. The degree bounds 48 per fine quaternion and 24 per intermediate quaternion therefore apply to every tensor coefficient, independently of $k$.

The one-link cap interpolation proof also holds for a polynomial with values in this normed tensor space. Choose the interpolation nodes using the norm, apply the scalar Lagrange identities coefficientwise, and take the norm by the triangle inequality. The scalar cap constants apply with no factor for tensor dimension. Consequently the [local integral and union bound](logarithmic_joint_sign.md#local-probability-of-a-block-containing-no-good-cell) apply to $F_k$ in place of $F_0$. If $\mathcal E$ denotes the event that some chosen block has no good cell, then
$$
\int_{\mathcal E}F_k\,d\nu\le\varepsilon_N\int F_k\,d\nu
$$
also when the integral vanishes.

On the complement of $\mathcal E$, the joint matrix has smallest singular value at least $\alpha_R/2$. Wick contraction on an orthonormal frame gives the Pfaffian of the restriction of $A^{-1}$ to its $2k$ rows, times the original body up to orientation. The restricted matrix has norm at most $\|A^{-1}\|\le2/\alpha_R$. Its determinant is the square of its Pfaffian. Hence $F_k\le(2/\alpha_R)^kF_0$ there. The remaining signed normalization is at least $(1-2\varepsilon_N)\int F_0\,d\nu$ since the sign is positive off $\mathcal E$. Combining the three inequalities proves the source estimate.

**First inverse moment.** In the absolute joint probability, $F_1/F_0=\|A^{-1}\|$ wherever $F_0>0$, by the unitary two-dimensional block form of a skew matrix. The intermediate block of $\mathcal L^{-1}$ is $L_2^{-1}$. Thus
$$
\mathbb E_{\rm abs}\|L_2^{-1}\|
\le \mathbb E_{\rm abs}\|\mathcal L^{-1}\|
\le\frac{2}{\alpha_R(1-\varepsilon_N)} .
$$
This simultaneous weak-coupling limit and the [divergent inverse moments at fixed stiffness](joint_pfaffian_boxes.md#spectral-consequence) use different sequences of measures.

**Separated two-row coefficients.** Take two unit source rows supported on regions at nine-cell graph distance $l$. Write $a=\log(1+\alpha_R/32)$. Multiplication by $e^{a\,{\rm distance}}$ changes $\mathcal L$ in norm by at most $8(e^a-1)=\alpha_R/4$ because only the eight unit-norm fine Wilson hops cross a cell face. On the complement of $\mathcal E$ the norm of the weighted inverse is at most $4/\alpha_R$. The charge form acts within each site. Integrating the original two-row coefficient, its absolute value divided by the signed partition is at most
$$
\frac{1}{1-2\varepsilon_N}
\left[
 \frac4{\alpha_R}e^{-al}
 +\frac{2\varepsilon_N}{\alpha_R(1-\varepsilon_N)}
\right].
$$
The second term uses the tensor-comass estimate on $\mathcal E$ and hence includes every singular configuration through the polynomial source insertion. These are unnormalized source coefficients in the integrand of the two-block joint theory. The unpinned bare propagator, the nonlinear logarithm of the source integral, later blocking levels and the mass Ward root require their own estimates.

[Independent AI review of the source tensor and orientation](log_sign_surgery_review.md)
