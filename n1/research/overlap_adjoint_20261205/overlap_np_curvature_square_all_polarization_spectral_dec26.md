# All-polarization spectral test for the physical curvature-square coefficient

26 December UTC. Research only, actual selected e=0 four-space SU(2) adjoint-overlap physical representation, all-axis AP, trivial external center background. This strengthens the single-highest-weight spectral bound in overlap_np_curvature_spectral_ward_dec26.md. It does not determine κ or prove a mass gap. Inputs: Cone d62c681a43badce702f3eccd0bf1cf00f0b3b70a Theorem 3, Generation 665ec8161370442f24ec4a74efc49f2925192fb7, Algebra 5d6e73239bb2937d3225e85794f27910c7446791, and exact reduced q action #946. Use the inherited fixed physical source fields (the same fields mapped by #955 for low separated products, not independently refitted currents). All assumptions of the actual common charge domain remain in force.

## 1. Full tensor identity and consequences

Let S be the undotted two-spinor space with unitary alternating matrix ε and ε_{+-}=1, ε_{-+}=−1. The field O_{abcd} spans the symmetric Spin(4) (2,0) line, K_{abc} its (3/2,0) source, and D_{abc}=∂_{(a}^{dotα} J_{b|dotα|c)} the symmetric three-spinor derivative of the same current. The #946 highest identity is q_+ O_{++++}=0, q_- O_{++++}=κ D_{+++}. Full Spin(4) covariance then determines the entire q map:
$$
 q_e O_{abcd}=-\frac{\kappa}{4}(\epsilon_{ea}D_{bcd}+\epsilon_{eb}D_{acd}+\epsilon_{ec}D_{abd}+\epsilon_{ed}D_{abc}).\tag{1}
$$
Indeed S⊗Sym⁴ S=Sym⁵ S⊕Sym³ S. The highest Sym⁵ component vanishes, so covariance implies the full Sym⁵ map vanishes; after that q_- acting on O++++ detects the entire unique Sym³ image, including its operator multiplicity, by the highest-vector identity. Coefficient and sign follow from ε_{-+}=−1. This argument requires covariance of the actual local flux, not a naive classical derivative of the pointwise product.

If κ≠0, every D component is in the range of any nonzero q_η=η^e q_e. In a basis with η^e ε_{ea}=δ_{a+}, q_η acts on the component of O containing k minus indices (k=0,1,2,3) as −κ(4−k)D_k/4; inverting those four nonzero coefficients gives smearing/profile-preserving primitives. Also q_± D=0: any fixed q is nilpotent and D lies in its image, alternatively use q_-q_+O=0 and covariance. This is stronger than a single polarization exact identity, but not an assertion of positive-energy vanishing: the adjoint supercharges need not annihilate D.

## 2. Quantitative all-polarization spectral bound

For a common positive-time h from the physical charge domain set ψ_k=√(binom(4,k)) [O_{+^{4-k}−^k}(h) Ω], k=0,…,4, and χ_l=√(binom(3,l)) [D_{+^{3-l}−^l}(h) Ω], l=0,…,3. These are orthonormal tensor-coordinate weights, not an assumption about the Hilbert-state Gram matrix. Let μ_O(B)=Σ||Π(B)ψ_k||², μ_D(B)=Σ||Π(B)χ_l||².

Write {Q_i,Q_j†}=a P_{ij}, P=E I+⃗p·σ, a>0, λ_±=E±|⃗p|; use the actual reflection/adjoint convention in Cone. The Q_i commute with joint spectral projections; the local identity passes to corresponding positive-time state identities. For each fixed complex spinor coefficient and each component of ψ, source Q Gram is bounded by the anticommutator Gram as in the anomaly-lightcone proof. By a scalar dominating measure for all cross and diagonal Gram entries, the inequalities hold almost everywhere for all constant spinors using a countable dense set. Thus momentum-dependent measurable eigenprojections of P are also legitimate after taking densities. Use the coefficient convention conjugate to the Gram's action if needed so the scalar anticommutator bound of chosen η is a λ_- for a unit vector.

The linear map of the D four-component vector to the five Q_η ψ components is −κ times multiplication by the unit spinor η^e ε_{ea}, symmetrized once. For an adapted frame its nonzero singular values squared are
$$
 |\kappa|^2\frac{\binom4k}{\binom3k}\frac{(4-k)^2}{16}
    =|\kappa|^2\frac{4-k}{4},\quad k=0,1,2,3.
$$
This computation holds for the full Hilbert or spectral Gram, without assuming different components orthogonal, because the operator on the finite tensor-coordinate space has T†T≥|κ|² I/4. Under any rotation the finite-coordinate spin matrices are unitary in these binomial weights. Summing the five anticommutator inequalities with q_η chosen for the smaller eigenvalue gives the PSD-density inequality
$$
 \boxed{\quad |\kappa|^2\,d\mu_D(p)\le4a\lambda_-(p)\,d\mu_O(p).\quad}                    \tag{2}
$$
The binomial normalization matters to the numerical constant, but not the lightcone zero or integrability. No simultaneous diagonalization of the interacting component spectral Gram is assumed.

Thus if κ≠0 no nonzero lightcone spectral component of the whole D tensor is possible. This removes the exceptional spin-axis ray of the single highest-weight bound. In fact at λ_-=0 the right side vanishes even at zero momentum; the derivative D was already vacuum-orthogonal. On timelike support,
$$
 \int\frac{d\mu_D}{\lambda_-}\le\frac{4a}{|\kappa|^2}\sum_k\|\psi_k\|^2 .\tag{3}
$$
For finite energy E≥ε, invariant mass fraction s/E²≤δ, λ_- = s/λ_+≤δ E; integrating bounded-energy windows gives a linear small-invariant-mass suppression in that window. A future physical separated spectral measurement that certifies nonzero D lightcone weight would force κ=0 in the exact normalization. Absence of weight does not prove κ≠0. No mass gap or numerical spectral threshold is inferred.

## 3. Conditional double Q primitive at the Hilbert-state level

If κ≠0, Q_i χ_l=0 on the inherited state domain for every i,l. With Q_1=Q_+, Q_2=Q_-, same-chirality anticommutation and the physical adjoints give, for such χ,
$$
 Q_1 Q_2 Q_2^\dagger Q_1^\dagger\chi
  =a^2(P_{22}P_{11}-P_{21}P_{12})\chi=a^2\det P\,\chi .
$$
For example Q_2 Q_2† Q_1†χ=aP22 Q_1†χ−aP21 Q_2†χ. Therefore on bounded strictly timelike spectral cutoffs Π(U), the explicit ordered primitive
$$
 X_U=(a^2\det P)^{-1}Q_2^\dagger Q_1^\dagger\Pi(U)\chi
$$
satisfies Q_1Q_2 X_U=Π(U)χ, and its norm² equals ∫_U (a² det P)^−1 dμ_χ. A sufficient condition for a Hilbert limit of these primitives is ∫_{s>0} s^−1 dμ_χ<∞, s=det P=λ_+λ_-. By (2), it follows from
$$
 \int_{E>0}\lambda_+^{-1}d\mu_O<\infty .\tag{4}
$$
One must also specify the closed composition domain. With (3), (4), and the original spectral charge energy form domain, the single intermediate Q_2X_U is Cauchy when ∫λ_-^−1 dμ_χ is finite, since its norm² is bounded by a first-momentum eigenvalue times 1/(a² det P) ≤1/(aλ_-). Closedness of Q_2 and Q_1 then proves Q_1Q_2 X=χ. This is only a Hilbert-space primitive, not a local polynomial primitive or a statement about local Q-cohomology.

Condition (4) is not a consequence merely of finite norm. A useful sufficient supplier is the positive covariant spin-(2,0) Källén–Lehmann matrix of the same O field, with nonzero-momentum invariant-mass measure locally finite after covariant tensor extraction. In the timelike part the little group SU2 acts irreducibly on Sym⁴ S, so the positive matrix is a scalar at rest and after the boost is proportional to (P/m)^{⊗4} restricted to Sym⁴ S. Thus absorb m^-4=s^-2 into a positive invariant-mass measure and use matrix P^{⊗4}. Local finiteness of the latter density can be recovered from positivity on a compact nonzero-spatial-momentum shell with E bounded away from zero because trace(P^{⊗4})≥λ_+⁴ there. Near p=0, multiplying by λ_+^-1 changes trace bound from O(E⁴) to O(E³); d³p/(2E) is integrable for bounded mass. A covariant massless helicity contribution in this chiral tensor type similarly has positive (rank-one) P^{⊗4} factor on λ_->0 limit or null shell; the same measure estimate works. The Lorentz-invariant zero-four-momentum expectation of O vanishes by nontrivial spin; in a nonunique-vacuum representation, zero-energy spin states need to be excluded separately or removed by the spectral cutoff. At high energy λ_+^-1 is bounded, so no extra ultraviolet condition follows beyond existing finite smeared-state norm. This paragraph is conditional on that covariant positive spectral representation; do not infer it solely from Euclidean finite-volume covariance or from a scalar Källén–Lehmann formula. Equations (1)–(3) do not require this extra input; the double primitive is explicitly conditional.

## 4. Research interpretation

The exact descendant-line mechanism has now a full-spin, not merely highest-polarization, consequence: κ≠0 forbids D current-derivative massless-shell excitations, and makes D q-exact for every choice of same-chirality supercharge. It cannot establish κ/r_A, its loop order, or extra NP contributions. The actual shared physical source and spectral tests remain the goal. The all-polarization inequality is independent of finite regulator toron singularities and raw-source simulations, and should not be identified with one of their O(g²) coefficients.
