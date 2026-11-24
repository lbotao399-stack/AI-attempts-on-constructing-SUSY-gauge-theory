# Removing the contact from the full native fermion density

Use the native periodic three-to-one physical block, trivial center background and zero component angles. At fixed coarse links the raw polynomial is the integral of $\exp(-\chi^TCD\chi/2)$ with weight $e^{-S_g/g^2}\mathcal W(L_f)\,dH/\operatorname{Pf}(2C)$. Here $D$ is the site Dirac matrix on the retained coarse spinors, $C$ is charge conjugation and $L_f$ is the gapped lift. Use the exact source polynomial $Y(\eta)$ of the physical block, with its contact removed, and take its inverse Berezin Fourier transform in all retained sources. Denote this density by $\widetilde Z$. It retains all coefficients, including fermion-saturated sectors. [Physical density, source and normalization, §§1–5](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7c62ba71c9e4894236129c370281db5d34cac63b/n1/physical_gluino_block.md)

## Body and axial selection

For a single fine configuration, multiply the raw source polynomial by $\exp(t\eta^T C^{-1}\eta/4)$, where $0\le t\le1$. The endpoint $t=1$ removes the physical contact. For $t<1$, direct Grassmann Gaussian transformation gives the contribution, apart from the same lifted weight,

$$
\frac{\operatorname{Pf}\!\left(C(1-tD/2)\right)}{\operatorname{Pf}(C)}
\exp\!\left[-\tfrac12\chi^T C D(1-tD/2)^{-1}\chi\right].
$$

Indeed, when $D$ is invertible its source covariance after removing this fraction of the contact is $(D^{-1}-t/2)C^{-1}$. Matching the source-free integral in the inverse transform fixes the prefactor, with value one at $t=0$. The Pfaffian square gives $\det(1-tD/2)$ and continuation in $t$ fixes the sign. The identity extends to singular $D$ by continuity, or by the complementary minors of the finite Berezin transform. Since $D$ is normal on $|1-z|=1$, $1-tD/2$ is invertible for $t<1$. Its determinant is positive there by conjugate pairing and its real eigenvalues. The endpoint coefficients exist by polynomiality of the original transform. The body (degree-zero coefficient) relative to the lifted normalization on any positive lifted fiber is therefore

$$
\frac{\widetilde Z(0)}{Z(0)}
 =\mathbb E_{\mathrm{lift}}
 \frac{\operatorname{Pf}(C(1-D/2))}{\operatorname{Pf}(C)}\ge0.
$$

It is positive precisely when $2$ is absent from the spectrum on a set of positive lifted weight. This condition concerns a top source coefficient. The physical vacuum normalization instead takes the value of $Y$ at zero source. The lift, background Dirac matrix and the polynomial formula used here are those of the physical block.

The two source chiralities have equal multiplicity. Berezin Fourier transformation takes a monomial to its complementary monomial with a fixed sign. The exact axial law $Y(e^{t\gamma_5^T}\eta)=e^{-4qt}Y(\eta)$ on integral charge $q$ therefore makes the inverse transform invariant under $\chi\mapsto i\gamma_5\chi$ in every sector. The top source monomial has weight zero, so the body vanishes in each nonzero-charge sector. Wherever the summed body is positive, the finite Grassmann logarithm of $\widetilde Z/\widetilde Z(0)$ exists and is invariant. In particular, its scalar Majorana mass component vanishes since $\chi^TC\chi$ changes sign. This argument includes the higher-degree terms and uses no inverse physical two-point matrix. [Source selection at every retained scale](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7c62ba71c9e4894236129c370281db5d34cac63b/n1/physical_gluino_block.md#5-iterating-the-sector-ward-identity-at-arbitrary-physical-resolutions)

## The even periodic torus

At flat identity links the coarse-cell average has real, smooth, compactly supported weight $\rho$. For nonzero coarse momentum $k$ the contact-removed covariance, with $C$ stripped, is

$$
D(k)^{-1}-\tfrac12
 =\sum_{\substack{l\in\mathbb Z^4\\\mathrm{reciprocal\ images}}}
 |\widehat\rho(k+2\pi l)|^2
 [i\gamma\cdot(k+2\pi l)]^{-1}.
$$

If all components of $k$ are $0$ or $\pi$, then $l\mapsto-l-k/\pi$ pairs opposite nonzero continuum momenta with equal weights and opposite inverses. Hence $D(k)=2$. At $k=0$, the constant Dirac zero modes map onto all twelve spin-color constants; $D(0)=0$. In particular, on a $6^4$ fine torus with $2^4$ coarse sites there are exactly $15\cdot12=180$ eigenvectors at $2$ and twelve at zero. All momenta here have real site plane waves. In a real orthogonal momentum basis the $t\uparrow1$ density is constant on the twelve zero directions and a nonzero top form on the remaining 180 directions. For each skew pair of unit charge normalization at $D=2$ its factor is $(1-t)-2\chi_1\chi_2$. Thus the full flat deconvolution is a nonzero polynomial of degree exactly 180 with zero body. The original $D$ has a zero only on the constant spinors. [Covariant smooth averaging and Bloch lifts](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7c62ba71c9e4894236129c370281db5d34cac63b/n1/joint_bv.md) · [Coarse propagator and kernel identification](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7c62ba71c9e4894236129c370281db5d34cac63b/n1/physical_gluino_block.md)

Merely choosing odd coarse periods cannot give a uniform free local logarithm. Along coarse periods $L$ odd, take the axial momentum at distance $\pi/L$ from $(\pi,0,0,0)$. The series above has bounded first derivative in a fixed neighborhood of that corner by rapid decay and the gap to zero continuum momentum. The norm of the contact-removed covariance is at most $C\pi/L$. If it is invertible there, the quadratic logarithm has operator norm at least $L/(C\pi)$ on that mode. A zero there already prevents a logarithm of the full density. This excludes a volume-independent absolutely summable free quadratic kernel, including a volume-independent exponentially decaying kernel.

## Finite interacting fiber

Fix the $6^4$ fine torus and coarse links equal to identity. Write $u$ for the free fine-link logarithms in the root-preserving tree gauge, and $d$ for their finite real dimension. At the origin $C(1-D/2)$ has rank 12. Near it $D(u)-D(0)$ has norm at most $C\|u\|_2$ by the gapped resolvent and bounded link derivatives. Every term of the Pfaffian expansion must contain at least 90 perturbing two-forms: at most six factors can come from the rank-twelve form. Hence the body integrand divided by its lifted weight lies between zero and $C\|u\|_2^{90}$ near the origin. The raw Grassmann polynomial and its deconvolution depend continuously on the links and are bounded on this fixed admissible chart. [Gapped link derivatives](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7c62ba71c9e4894236129c370281db5d34cac63b/n1/gluino_gauge_response.md)

The original action on this tree fiber obeys $S_g\ge c\|u\|_2^2$; near zero $S_g\le C\|u\|_2^2$. The four-corner action satisfies the same bounds since its positive terms include at least one quarter of the original action and it is smooth at the minimum. The gapped heat weight is bounded and bounded away from zero on the small chart. The Haar integral on $|u|\le g$ therefore gives a lower bound $c'g^d$ on the lifted normalization. The upper expectation of $\|u\|_2^{90}$ on the small chart is bounded by a constant times
$$
g^{-d}\int_{\mathbb R^d}\|u\|_2^{90} e^{-c\|u\|_2^2/g^2}\,d^du = C_d g^{90}.
$$
The probability outside that chart is exponentially small in $1/g^2$. Consequently $0\le\widetilde Z(0)/Z(0)\le C g^{90}$ for small positive $g$. The coefficient of the 180 corner generators in $\widetilde Z/Z(0)$ tends to its nonzero flat value by the same concentration estimate. [Tree gauge and coercivity](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7c62ba71c9e4894236129c370281db5d34cac63b/n1/vacuum_gauge_integral.md) · [Four-corner positive action](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7c62ba71c9e4894236129c370281db5d34cac63b/n1/plaquette_rotations.md#2-an-exactly-invariant-four-corner-action)

If $\widetilde Z(0)>0$, let $M$ be the largest absolute coefficient of the positive even degrees through 180 in $\log(\widetilde Z/\widetilde Z(0))$ in this fixed momentum basis. Exponentiation contributes at most 90 nonconstant factors to the specified monomial, bounding its normalized coefficient by $C'(1+M)^{90}$. The preceding lower bound on this coefficient gives $M\ge c''/g-1$. Finite-dimensional equivalence of norms gives the same divergence in site coordinates up to a constant. If the body vanishes there is no such logarithm. This proves a failure of a weak-coupling-uniform bound on the complete logarithm on an actual compact interacting fiber; it does not identify the divergent coefficient as a mass. The fiber, the volume and the ordered limit $g\downarrow0$ are fixed in this assertion.

For a positive-body example on the same regulator, keep one coarse site after blocking a $3^4$ fine torus. At coarse identity and flat fine links, $D=0$ on the twelve-dimensional retained space. The body integrand equals one there and remains strictly positive in an open neighborhood of positive conditional Haar measure. Its nonnegativity elsewhere implies positivity of the full interacting body on this fiber for every $g>0$. Thus the algebraic axial mass exclusion can hold in a genuine interacting example, while the even-torus calculation rules out the proposed uniform argument for its identification as a renormalized local soft-mass coefficient. Full B08 credit remains open.
