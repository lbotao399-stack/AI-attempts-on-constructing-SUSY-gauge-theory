# C07: the complete quartic coefficient and the missing gauge-covariance estimate

**Assessment:** C07 remains incomplete on both native routes. No milestone point is earned by the results below. They give the complete coefficient formula, a local leading weak-coupling coefficient for the correct lifted law, and a precise obstruction to replacing that law by the physical source-free conditional law.

**Source snapshot:** `a0807675f124c27be485c4fbb7f84976ba4956c5`.

The principal inputs are `physical_gluino_block.md` §§1,3–4; `physical_block_fluctuations.md` §§1–3; `projected_gluino_fluctuations.md` §§1–3; `vacuum_gauge_integral.md` §§1–5; and `plaquette_rotations.md` §2. The source identities retain the full Majorana field. No spectral deletion, spin/color restriction, or replacement of the regulator is used here.

## 1. The density coefficient and the interaction coefficient are different

Fix coarse links and a fine-charge fiber of nonzero lifted weight. All expectations in this section use exactly

\[
e^{-S_g/g^2}\mathcal W(L_f)\,\mathrm dH
\]

normalized on that fiber. This is the law in the constant Grassmann coefficient of the exact coarse density. It is not the physical law obtained after integrating the retained coarse spinors.

The complete fourth-degree term of the normalized density is

\[
\left[\frac{Z_q(U,\chi)}{Z_q(U,0)}\right]_4
=\frac18\mathbb E[(\chi^TCD\chi)^2].
\]

The complete fourth-degree term of its negative logarithm is

\[
S_4=-\frac18\mathbb E[(\chi^TC(D-\bar D)\chi)^2].
\]

For the following coefficient formula, each label includes a coarse position, one of the four spin indices and one of the three color indices. For four distinct labels in increasing order, coefficient extraction gives

\[
\begin{aligned}
\left[\frac{Z_q(U,\chi)}{Z_q(U,0)}\right]_{i j k l}
={}&\mathbb E[(CD)_{ij}(CD)_{kl}
 -(CD)_{ik}(CD)_{jl}+(CD)_{il}(CD)_{jk}],\\
[S_4]_{i j k l}
={}&-\operatorname{Cov}((CD)_{ij},(CD)_{kl})
 +\operatorname{Cov}((CD)_{ik},(CD)_{jl})
 -\operatorname{Cov}((CD)_{il},(CD)_{jk}).
\end{aligned}
\]

Here covariance is bilinear, without complex conjugation, as required by the Grassmann coefficient. These formulas determine every spin/color/position component and every antisymmetric permutation. They are not a trace estimate.

Even a deterministic Gaussian action has a nonzero fourth density coefficient: it is the product of its quadratic coefficients. Two internally local pairs can be arbitrarily far apart. Its fourth logarithmic coefficient is identically zero. Therefore a connected four-point rooted norm must be applied to the logarithmic interaction after removing the disconnected quadratic product; the raw density coefficient cannot itself be called a local interaction kernel.

For specificity, extend the displayed action coefficient antisymmetrically and consider the usual rooted norm

\[
\sup_i\sum_{j,k,l}
 e^{\theta\,\operatorname{tree}(i,j,k,l)}
 |[S_4]_{i j k l}|,
\qquad \theta>0.
\]

The tree length is the shortest lattice-tree length joining the four positions; the three internal spin/color sums are all included. The finite exact check below also computes the unweighted norm. Failure of that weaker norm is sufficient to exclude this exponential norm.

## 2. The physical Pfaffian cannot be omitted or silently inserted

On a fiber with positive physical source-free mass,

\[
\mathbb E_{\mathrm{physical}}[F\mid U]
=\frac{\mathbb E_{\mathrm{lifted}}[
 F\,\operatorname{Pf}(CD)/\operatorname{Pf}(2C)\mid U]}
 {\mathbb E_{\mathrm{lifted}}[
 \operatorname{Pf}(CD)/\operatorname{Pf}(2C)\mid U]}.
\]

The denominator is the further coarse Berezin integral relative to the lifted normalization. In sectors with an identically zero source-free coefficient there is no such normalized physical conditional probability; their full source polynomials remain necessary.

Consequently replacing the covariance in the formula for the actual action by the physical-law covariance changes the quartic coefficient. The two conditional-variance theorems in `projected_gluino_fluctuations.md` concern different means and different laws. Only the lifted-law one is the contraction of the coarse action quartic in §1.

The exact finite certificate includes two backgrounds whose physical Pfaffians are unequal. It verifies directly that their lifted and physically reweighted logarithmic fourth coefficients differ.

## 3. A positive partial result: the full leading lifted coefficient is local

This result is at the coarse identity, with the fundamental threshold and strict tree-chart margin of `vacuum_gauge_integral.md`. First fix the finite volume and let the coupling tend to zero. It does not assert a uniform approximation along the physical sequence.

Use all free Pauli link coordinates of the root-identity forest, and rescale their logarithms by (g). Let (H_g) be the unit-coupling gauge Hessian restricted to these coordinates, as in the vacuum-fiber proof. Its subscript is the existing gauge-Hessian notation, not an additional coupling dependence. The source proves

\[
H_g\ge c_0\mathbf1
\]

with a size-independent (c_0>0). Its matrix entries have exponential decay because the free reconstruction and gauge filter do. Restriction to the forest coordinates preserves the weighted row/column bounds. Conjugating by an exponential of a one-Lipschitz lattice function changes the Hessian in norm by at most a constant times the exponent. Choose the exponent so this change is at most (c_0/2). The inverse resolvent identity then proves a volume-independent exponential kernel bound for (H_g^{-1}).

The actual lifted weight has a positive smooth value at the vacuum. The strict Gaussian coercivity and the finite-dimensional Haar bounds justify dominated convergence after rescaling at each fixed volume. The first derivative of the complete site Dirac operator obeys the two-ended locality estimate already proved in `projected_gluino_fluctuations.md` §3. Thus coefficientwise,

\[
\boxed{
\lim_{g\downarrow0}\frac{S_4}{g^2}
=-\frac18\sum_{e,e'}(H_g^{-1})_{ee'}
 (\chi^TC\,\partial_eD(0)\chi)
 (\chi^TC\,\partial_{e'}D(0)\chi).
}
\]

The coordinate labels (e,e') include every free fine edge and every Pauli direction. All coarse spin and color variables remain in this formula. Quadratic second-derivative terms cancel between the density fourth coefficient and its disconnected subtraction.

Here is the rooted estimate, rather than a contraction of it. Write the anchor-distance versions of the derivative and covariance bounds as

\[
\begin{aligned}
|(C\partial_eD(0))_{ij}|
 &\le C_D e^{-\lambda[\operatorname{dist}(i,e)+\operatorname{dist}(j,e)]},\\
|(H_g^{-1})_{ee'}|
 &\le C_H e^{-\mu\operatorname{dist}(e,e')}.
\end{aligned}
\]

Use fine-unit graph distance; coarse positions form a sublattice. Fixed link-end offsets are included in these constants. The path through the two edge anchors connects all four external positions. For (0<\theta<\min(\lambda,\mu)), multiplication by the tree weight leaves the same sums with positive rates (lambda-\theta,mu-\theta). Summing the three external positions and both anchors gives

\[
\begin{aligned}
&\sup_i\sum_{j,k,l}e^{\theta\operatorname{tree}(i,j,k,l)}
 \left|\lim_{g\downarrow0}g^{-2}[S_4]_{ijkl}\right|\\
&\quad\le
3\,12^5 C_D^2C_H
\left(\frac{1+e^{-(\lambda-\theta)}}{1-e^{-(\lambda-\theta)}}\right)^{16}
\left(\frac{1+e^{-(\mu-\theta)}}{1-e^{-(\mu-\theta)}}\right)^4.
\end{aligned}
\]

The factors count the three antisymmetric pairings, three external spin/color sums, two Pauli-edge-coordinate sums, and five lattice sums. Periodic sums are bounded by the corresponding sums on the cover. This proves a full rooted bound for the leading coefficient, uniformly in size.

### Four-corner route

Repeat the fixed-volume dominated-convergence argument with the four-corner gauge action itself. Its coercive bound follows from its bound below by one quarter of the original action. It has the same free Hessian, the same fine reconstruction, the same lifted factor and the same Dirac derivatives. Therefore its leading lifted fourth coefficient equals the displayed one. No equality of the two finite-coupling normalized laws has been assumed.

### What this partial result does not prove

There is no bound here on the rooted norm of the difference between the actual fourth kernel and (g^2) times its leading coefficient, uniform in volume. Nor is there a corresponding theorem for all allowed external coarse links and their exceptional sets. Fixed-volume convergence cannot be evaluated at (g^2=K/\log N) without those missing estimates. These are exactly the missing parts of C07, so this result earns no point.

## 4. A physical-law obstruction visible in the actual vacuum Pfaffian

The fixed-volume physical conditional weak-coupling law at the coarse identity is different even at leading order. `vacuum_gauge_integral.md` §§3–4 proves that the full gluino weight supplies

\[
4\det(\bar u^T\bar u),
\]

where the twelve entries of the four-by-three fine-mean matrix \(\bar u\) are independent centered Gaussians of variance \(\nu=\sigma^2/V_c\) before this reweighting. All remaining fine Gaussian variables are still integrated.

The exact Gaussian moments are

\[
\mathbb E\det(\bar u^T\bar u)=24\nu^3,
\qquad
\mathbb E[\|\bar u\|^2\det(\bar u^T\bar u)]=432\nu^4.
\]

The second identity follows by Gaussian integration by parts: the determinant is homogeneous of degree six in twelve variables, so the squared-radius expectation is multiplied by (12+6=18). Orthogonal row and color invariance makes all twelve weighted variances equal. Hence

\[
\boxed{
\operatorname{Cov}_{\mathrm{Pfaffian\ weighted}}(\bar u)
=\frac32\nu\mathbf1_{12}.
}
\]

For any two real linear observables of the full constrained Gaussian, decompose each into its conditional mean given \(\bar u\) and its independent Gaussian residual. Reweighting only \(\bar u\) changes the covariance by exactly

\[
\frac12\operatorname{Cov}_{\mathrm{Gaussian}}
 \bigl(\mathbb E[\text{first observable}\mid\bar u],
       \mathbb E[\text{second observable}\mid\bar u]\bigr).
\]

For translates of the same local observable with a nonzero regression coefficient on \(\bar u\), this additional covariance is a positive constant times \(1/V_c\), independent of their separation. The underlying constrained Gaussian covariance still decays exponentially.

Such local Dirac response measurements exist. The constant-input/constant-output block of the complete first derivative is exactly (3\gamma^\mu\operatorname{ad}(\bar u_\mu)), by the zero-mode response calculation. Conditioned on \(\bar u\), coarse translation invariance makes its local response blocks translates. Their sum has this nonzero constant block. The regression coefficients of individual fine coordinates are bounded uniformly: their covariances with a global fine mean are bounded by a constant divided by (V_c), by the exponential Gaussian covariance sum, and the mean covariance is (\sigma^2/V_c). Their two-ended exponential Dirac derivative bounds consequently imply uniform summability of the regressed response blocks. A measurement from one fixed finite list of fixed-range responses therefore has a regression coefficient bounded away from zero in each volume. The selected list member may depend on volume; pass to an infinite volume subsequence to keep that choice fixed. This already suffices to exclude a bound uniform in all volumes. Translating the chosen measurement keeps its coefficient unchanged within each volume.

This is a full four-field statement as well as a matrix-covariance statement. By gamma-five Hermiticity, a real linear measurement of a Dirac block is a linear combination of that block and the reverse block with fixed spin matrices; it is therefore a linear combination of entries of the Majorana skew matrix on the same finite set of sites. Contract the fourth coefficient with two such pair measurements in disjoint translated regions. The direct pairing gives the covariance just calculated. Each crossed pairing contains a Dirac response joining the two distant regions, whose two-ended derivative bound makes its Gaussian covariance and its regression correction exponentially small. Thus they cannot cancel the positive (1/V_c) contribution for sufficiently large separation. No trace contraction is used to infer a full kernel bound here.

Thus the leading physical-law Dirac covariance contains a rank-twelve long-range correction. It cannot obey a size-uniform bound of the form (C g^2 e^{-\mu\operatorname{distance}}) at all sufficiently small couplings: divide such a purported bound by (g^2), take the fixed-volume limit, and then compare (1/V_c) with an exponential at half the torus period.

**Scope:** this is a statement about the leading fixed-volume weak-coupling coefficient. The remainder has not been controlled uniformly in volume. It does not prove a nonlocality theorem on the logarithmic physical sequence. It also does not refute locality of the correct lifted-law action quartic in §1. It explains why importing the physical-law variance estimate into that action would be a substantive mistake.

## 5. Exact full-spin/color counterexample to the shortcut

The following is an independent algebraic countermodel to an inference from gapped microscopic locality and a (g^2) variance. It is not substituted for either native regulator.

Keep four spin components and all three color components at every site. Let the spin matrix be the product of the three spatial Euclidean gamma matrices, tensored with the color identity. It is anti-Hermitian, squares to minus identity, anticommutes with chirality, and has the Majorana transpose property. Call this matrix (A) in this subsection. For a real scalar (t), set

\[
D(t)=2tA(2+tA)^{-1}
=\frac{2t^2}{4+t^2}\mathbf1+\frac{4t}{4+t^2}A.
\]

This acts separately at each site. The lifted matrix (2+tA) has all singular values at least two. Direct multiplication gives

\[
D^TC=CD,\qquad
D^\dagger=\gamma_5D\gamma_5,\qquad
D+D^\dagger=D^\dagger D.
\]

Choose a single equiprobable sign and use (t=g) or (t=-g) at every site. The centered Dirac matrix is that common sign times (4gA/(4+g^2)). The variance trace per site is exactly

\[
12\left(\frac{4g}{4+g^2}\right)^2.
\]

Nevertheless the logarithmic fourth coefficient couples the local bilinear at every site to that at every other site with the same nonzero coefficient. In the explicit Majorana basis used by the check, the absolute sum of all unordered fourth coefficients containing any fixed generator is

\[
(6V_c-1)\left(\frac{4g}{4+g^2}\right)^2.
\]

The ordered rooted sum is six times this value. It grows with volume even without a distance weight. The source-free physical Pfaffian factor per site is exactly

\[
\frac{\operatorname{Pf}(CD(t))}{\operatorname{Pf}(2C)}
=\frac{t^6}{(4+t^2)^3}.
\]

It is identical for both signs. Including the physical Pfaffian therefore leaves this countermodel's long-range covariance unchanged.

The same logical problem survives the global Gaussian comparisons in the repository. Replace the two-point sign law by a common sign and independent amplitudes uniform on ([g,2g]). The joint law is a mixture of two product cubes. Relative to independent centered Gaussians of variance (g^2), its density is at most

\[
\tfrac12\exp\{[2+\tfrac12\log(2\pi)]V_c\}.
\]

Its sum of squared amplitudes lies between (V_cg^2) and (4V_cg^2). For (g\le1/2), the odd Dirac coefficient on each cube is at least (4g/5), so the covariance between distinct sites has a nonzero odd-odd contribution at least (16g^2/25). Physical Pfaffian reweighting preserves the common sign and conditional independence of amplitudes; the same lower bound holds. The per-site Pfaffian ratio between the two ends of this interval is (64[(4+g^2)/(4+4g^2)]^3\le64), so reweighting merely adds another volume-exponential factor to the global Gaussian density comparison.

These measures are not the project's local gauge Gibbs measure. They demonstrate precisely why volume-exponential density domination, an action moment, a fine inverse gap, and a variance trace cannot by themselves establish connected spatial decay.

## 6. The missing sufficient estimate

For the actual normalized lifted conditional law, a sufficient bridge would be a covariance inequality for smooth functions of the fine coordinates with an exponentially decaying kernel between their coordinate sensitivities, uniformly on the required coarse backgrounds. Applied to the two complete Dirac entries, the needed shape is

\[
\begin{aligned}
&|\operatorname{Cov}_{\mathrm{lifted}}((CD)_{ij},(CD)_{kl}\mid U)|\\
&\quad\le Cg^2\sum_{e,e'}
e^{-\mu\operatorname{dist}(e,e')}
\sup|\partial_e(CD)_{ij}|\,
\sup|\partial_{e'}(CD)_{kl}|.
\end{aligned}
\]

Together with the already proved two-ended Dirac derivatives, the rooted summation in §3 would then close the full logarithmic fourth kernel. One must prove this for the actual admissibility domain, gauge action, Haar Jacobian and gapped heat factor. A proof only on good coarse backgrounds must also give an adequate rooted estimate for their complement under the actual coarse measure.

Neither the vacuum action coercivity nor the comparison by \(e^{CV_c}\) times a product Gaussian supplies this covariance inequality. A uniform conditional mixing or equivalent source-cumulant argument is still required. For the four-corner route the same argument must use its own conditional measure. Positivity and action comparability alone do not transfer such a statement.

## 7. Exact replay

Run `python verify_quartic_obstruction.py`. It writes `quartic_certificate.json` and checks:

- every fourth Grassmann coefficient for one, two and three complete twelve-component sites, independently by exterior multiplication and four-by-four Pfaffians;
- the Majorana, chirality and Ginsparg–Wilson matrix identities;
- the full Pfaffian reweighting and the complete rooted fourth-coefficient sums;
- a case where physically reweighting unequal Pfaffians changes the fourth coefficient;
- all 144 covariance entries of the twelve-variable Gaussian weighted by the actual vacuum determinant polynomial.

These exact checks support the algebraic statements. They do not assert a new nonperturbative conditional-mixing theorem.
