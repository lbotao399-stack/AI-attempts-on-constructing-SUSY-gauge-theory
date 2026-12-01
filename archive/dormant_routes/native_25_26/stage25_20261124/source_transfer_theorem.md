# Uniform fermionic source bounds and a physical finite-cutoff Hamiltonian

**24 November 2026.** This note continues the positive Wilson–Majorana transfer construction. It keeps precisely one adjoint Majorana field and compact SU(2) gauge links. The new estimate controls every fixed-degree local Grassmann insertion, uniformly in the spatial volume, including backgrounds where the Majorana Pfaffian vanishes or changes sign. It is a fixed-cutoff result. No renormalized ultraviolet estimate, critical-mass trajectory, continuum limit, or supersymmetry algebra follows from it.

## 1. The local operator and the scope of the sources

Keep the preceding transfer construction's finite periodic spatial lattice, hopping parameter `0<kappa<1/6`, and nonnegative plaquette weight with absolutely convergent nonnegative character coefficients. There are `q=6 V_s` coherent fermion modes per time slice. For the spatial adjoint covariant shifts, the matrices already used there are

$$
B=1-\kappa\sum_{i=1}^3(T_i+T_i^\dagger),
\qquad
A=\mathrm i\kappa\sum_{i=1}^3
 (\epsilon\sigma_i)(T_i-T_i^\dagger).
\tag{1}
$$

The two-spinor antisymmetric tensor has `epsilon_(12)=1`; `A^T=-A`. The spatial shifts are real unitary matrices. Consequently

$$
(1-6\kappa)1\le B\le(1+6\kappa)1,
\qquad \|A\|\le6\kappa.
\tag{2}
$$

Write `c` for the column of canonical fermion annihilation operators. Its adjoint is a row. On the fermion Fock space, `Gamma(M)` acts by the exterior powers of the one-particle matrix `M`, including the identity on the empty state. The complete one-Majorana density operator is

$$
F_\kappa(U)=
e^{-c^TAc/(4\kappa)}
\det B\;\Gamma(2\kappa B^{-1})
e^{-c^\dagger A^\dagger(c^\dagger)^T/(4\kappa)}.
\tag{3}
$$

It is strictly positive for every spatial gauge configuration in the stated open hopping interval. Its finite-dimensional inverse exists even on a configuration where a complete many-time Majorana matrix has zero Pfaffian. These are different matrices.

Every source polynomial below has bounded continuous gauge-link coefficients and finite Grassmann degree. For normalized **physical** bounds, each insertion is gauge invariant. Odd gauge-invariant fermionic insertions, such as a gluino coupled to a gauge curvature, are included. Isolated colored insertions are not asserted to preserve the physical Hilbert space.

## 2. The exact source map, including odd signs and coincident terms

The coherent variables retain the preceding convention `psi=v`, `bar(psi)=u^T epsilon` for a four-component Majorana variable `(u,v)^T`. The bar labels an independent Grassmann row. Define the local source coefficient by the finite Berezin integral

$$
\begin{aligned}
F_\kappa[\mathcal O](U)
={}&\int[\mathrm d\bar\psi\,\mathrm d\psi]\,
 e^{-\bar\psi B\psi-\psi^TA\psi/2
                    -\bar\psi A^\dagger\bar\psi^T/2}\,
 \mathcal O(U,\psi,\bar\psi)\,
 |\sqrt{2\kappa}\psi\rangle
 \langle\sqrt{2\kappa}\bar\psi|.
\end{aligned}
\tag{4}
$$

Odd Grassmann coefficients anticommute with odd canonical fermion operators and odd Fock vectors. Coefficients are placed to the **left** of the chosen Fock basis vectors. Thus, for one mode,

$$
|\psi\rangle=|0\rangle-\psi|1\rangle,
\qquad
\langle\bar\psi|=\langle0|-\langle1|\bar\psi
=\langle0|+\bar\psi\langle1|.
\tag{5}
$$

The ordinary coefficient array of the coherent outer product is therefore

$$
\begin{pmatrix}
1&\sqrt{2\kappa}\bar\psi\\
-\sqrt{2\kappa}\psi&2\kappa\psi\bar\psi
\end{pmatrix}.
\tag{6}
$$

Its products must use the stated grading. Treating its odd coefficients as commuting scalars reverses odd-source signs. With the Berezin convention `integral bar(psi) psi=-1`, (4) for a one-mode positive number `B=b` and no pairing gives the exact table

$$
\begin{array}{c|c}
\mathcal O&F_\kappa[\mathcal O]\\\hline
1&\operatorname{diag}(b,2\kappa)\\
\psi&\sqrt{2\kappa}\,c\\
\bar\psi&\sqrt{2\kappa}\,c^\dagger\\
\psi\bar\psi&|0\rangle\langle0|\\
\bar\psi\psi&-|0\rangle\langle0|
\end{array}
\tag{7}
$$

First reorder each general monomial into all `psi` factors followed by all `bar(psi)` factors, retaining the complete Grassmann permutation sign. Within either list retain the specified order. The coherent eigenvector identities then give

$$
\boxed{
F_\kappa[\psi_{i_1}\cdots\psi_{i_r}
                 \bar\psi_{j_1}\cdots\bar\psi_{j_s}]
=(2\kappa)^{-(r+s)/2}
 c_{i_1}\cdots c_{i_r}\,F_\kappa\,
 c_{j_1}^\dagger\cdots c_{j_s}^\dagger.
}
\tag{8}
$$

This identity applies to both even and odd degree. Multiplying ordered coherent outer products at distinct time slices gives the prescribed order of the Grassmann insertions with no further guessed sign; their overlaps reproduce the temporal Wilson hoppings. The gauge coefficients multiply in their original order.

The corresponding bounded operator inserted between the transfer factors is

$$
\widehat{\mathcal O}_\kappa(U)
=F_\kappa(U)^{-1/2}
 F_\kappa[\mathcal O](U)
 F_\kappa(U)^{-1/2}.
\tag{9}
$$

The preceding Majorana reflection `Theta chi=-C gamma_0 chi(reflected time)` gives `Theta psi=bar(psi)^T` and `Theta bar(psi)=psi^T` at the reflected time in these coherent variables. The map is linear, respects this involution together with order reversal, and is **not** an algebra homomorphism at a coincident time slice. For example, in the one-mode table,

$$
\widehat\psi=b^{-1/2}c,
\quad
\widehat{\bar\psi}=b^{-1/2}c^\dagger,
\quad
\widehat{\bar\psi\psi}=-b^{-1}|0\rangle\langle0|,
\quad
\widehat{\bar\psi}\,\widehat\psi
=b^{-1}|1\rangle\langle1|.
\tag{10}
$$

The two last expressions differ by `-b^(-1)1`. The contact term is retained by (4), (8), and (9). Replacing a source polynomial by a naive product of individually mapped fields would lose it.

## 3. A volume-independent bound for half-conjugated fermions

We prove the needed estimate on the full `2q`-dimensional space of linear canonical fermion operators; no small-mode restriction is made. For the following computation only, set `P=A/(2 kappa)` and `M=2 kappa B^(-1)`. Introduce the column consisting of all annihilation operators followed by all creation operators. Conjugation by the three factors of (3) acts on this column with matrices

$$
\begin{pmatrix}1&0\\P&1\end{pmatrix},
\qquad
\begin{pmatrix}M^{-1}&0\\0&M^T\end{pmatrix},
\qquad
\begin{pmatrix}1&P^\dagger\\0&1\end{pmatrix}.
\tag{11}
$$

For example,

$$
\left[-\frac12c^TPc,c_k^\dagger\right]
=\sum_jP_{kj}c_j,
\qquad
\Gamma(M)c\Gamma(M)^{-1}=M^{-1}c.
\tag{12}
$$

Successive conjugations multiply the coefficient matrices in reverse order. Thus conjugation by the complete `F_kappa` has the positive Hermitian matrix

$$
S=
\begin{pmatrix}1&P^\dagger\\0&1\end{pmatrix}
\begin{pmatrix}M^{-1}&0\\0&M^T\end{pmatrix}
\begin{pmatrix}1&0\\P&1\end{pmatrix}.
\tag{13}
$$

The transpose in the creation block is essential. Here `M` is real symmetric; the same positivity argument also works for a positive Hermitian `M` because `M^T` is positive Hermitian.

Equations (2) give `||P||<=3`, so each triangular factor and its inverse has norm at most four. Therefore

$$
\boxed{
\|S\|,\ \|S^{-1}\|
\le16\max\left\{
\frac{2\kappa}{1-6\kappa},
\frac{1+6\kappa}{2\kappa}\right\}.
}
\tag{14}
$$

To justify the half power, equip the finite operator space with its Hilbert–Schmidt inner product. The linear map `X -> F_kappa X F_kappa^(-1)` is positive selfadjoint: in an orthonormal eigenbasis of `F_kappa`, its eigenvalues are the positive ratios of eigenvalues of `F_kappa`. The span of the annihilation and creation operators is invariant; it is consequently a reducing subspace. These `2q` operators are orthogonal with common Hilbert–Schmidt norm. Functional calculus therefore shows that conjugation by `F_kappa^(1/2)` acts with the matrix `S^(1/2)`, and conjugation by `F_kappa^(-1/2)` acts with `S^(-1/2)`.

For any linear combination `X` of the canonical annihilation and creation operators, the canonical anticommutation relations give

$$
XX^\dagger+X^\dagger X
=\|\text{coefficient row of }X\|_2^2\,1.
\tag{15}
$$

Its operator norm is at most the Euclidean norm of that row. Combining (14)--(15) bounds each half-conjugated elementary fermion by

$$
\left\|F_\kappa^{\pm1/2}c_iF_\kappa^{\mp1/2}\right\|,
\quad
\left\|F_\kappa^{\pm1/2}c_i^\dagger F_\kappa^{\mp1/2}\right\|
\le4\sqrt{\max\left\{
\frac{2\kappa}{1-6\kappa},
\frac{1+6\kappa}{2\kappa}\right\}}.
\tag{16}
$$

No dimension or spatial-volume factor occurs.

## 4. All local source coefficients are uniformly bounded

For a normal-ordered monomial of total degree `r+s`, substitute (8) into (9). Its annihilation factors become `F_kappa^(-1/2)c_iF_kappa^(1/2)`, and its creation factors become `F_kappa^(1/2)c_j^dagger F_kappa^(-1/2)`. Submultiplicativity and (16) give

$$
\boxed{
\left\|\widehat{
\psi_{i_1}\cdots\psi_{i_r}
\bar\psi_{j_1}\cdots\bar\psi_{j_s}}\right\|
\le
\left[
16\max\left\{
\frac1{1-6\kappa},
\frac{1+6\kappa}{4\kappa^2}
\right\}\right]^{(r+s)/2}.
}
\tag{17}
$$

For a linear smear, the right side is additionally multiplied by the Euclidean norm of its coefficient row; finite sums of monomials are bounded by the sum of the corresponding coefficient bounds. In particular, if a local polynomial is written as a finite sum of normal-ordered monomials with bounded gauge coefficients `f_alpha(U)` and respective degrees `d_alpha`, then

$$
\boxed{
\|\widehat{\mathcal O}_\kappa\|
\le\sum_\alpha\|f_\alpha\|_\infty
\left[
16\max\left\{
\frac1{1-6\kappa},
\frac{1+6\kappa}{4\kappa^2}
\right\}\right]^{d_\alpha/2}.
}
\tag{18}
$$

For fixed support, fixed degree and hopping parameter in any compact subinterval of `(0,1/6)`, this bound is independent of the number of spatial sites. At the free massless hopping value `kappa=1/8`, the elementary coherent-field bound in (17) is exactly `8 sqrt(7)`.

The bound is on the **joint source coefficient** represented by a physical operator. It does not estimate a background inverse of the many-time Majorana matrix and does not divide a Pfaffian minor by a background Pfaffian. It therefore remains applicable when those background quantities have zeros or either sign. The estimate is not asserted to remain finite as `kappa` tends to `1/6`.

## 5. Physical thermal traces, the temporal holonomy, and all source insertions

The preceding proof constructed `T=M_g K M_g`, where `M_g(U)=[v(U)F_kappa(U)]^(1/2)`, `v` is the spatial plaquette weight, and

$$
K(U,V)=\prod_{\ell\ \mathrm{spatial\ bond}}W(U_\ell^{-1}V_\ell).
\tag{19}
$$

The integral operator `K` is positive and trace class. Indeed, on one SU(2) link its eigenvalue in the irreducible representation of dimension `n+1` is `a_n/(n+1)`, with multiplicity `(n+1)^2`; its trace is `sum (n+1)a_n=W(1)<infinity`. On all links and the finite fermion space its trace is `2^q W(1)^(3 V_s)`. The bounded multiplication factors therefore make `T` positive trace class.

Time-independent spatial gauge transformations act unitarily and commute with `T`. The physical Hilbert space is their common invariant subspace. It is nonzero, and the earlier invariant boundary vector has a strictly positive matrix element of `T`; hence `T` is nonzero on that subspace. For every positive integer `N_t`,

$$
0<\operatorname{Tr}_{\mathrm{physical}}\mathcal T^{N_t}<\infty.
\tag{20}
$$

Periodic temporal gauge fixing does **not** remove every temporal link. It leaves one temporal holonomy at each spatial site. The recursive gauge change sets the other temporal links to the identity; normalized Haar invariance and the unit adjoint Grassmann Jacobian leave one Haar integral over these holonomies. If `G(h)` is their unitary action, the resulting exact equality is

$$
\int\!\mathrm dh\,
\operatorname{Tr}\bigl(G(h)\mathcal T^{N_t}\bigr)
=\operatorname{Tr}_{\mathrm{physical}}\mathcal T^{N_t}.
\tag{21}
$$

For completeness, each nonzero eigenspace of the compact operator `T` is finite dimensional and invariant under the compact gauge group. Decompose it into irreducible gauge representations. The Haar integral of the character is one for a trivial representation and zero for every nontrivial representation. Summing over the trace-class spectrum proves (21), with absolute convergence justifying the exchange. The same argument applies to trace-class words containing gauge-invariant bounded insertions.

The ordinary fermion trace closes coherent time with a minus sign, giving **antiperiodic** Majorana temporal boundary conditions, twisted by the retained gauge holonomy. The trace with fermion parity inserted instead gives **periodic** Majorana boundary conditions. It is a supertrace and need not be positive or nonzero. Neither boundary condition is silently exchanged for the other. A one-mode check with `A=0` gives `Tr F=b+2 kappa`, while the parity-weighted trace is `b-2 kappa`, exactly matching the two temporal self-hoppings.

If an insertion occupies a time slice, the identity

$$
M_g(U)\widehat{\mathcal O}_\kappa(U)M_g(U)
=v(U)F_\kappa[\mathcal O](U)
\tag{22}
$$

is exact. Multiplication of coherent kernels therefore identifies every ordered local source coefficient in the physical antiperiodic path integral with

$$
\frac{
\operatorname{Tr}_{\mathrm{physical}}
 \bigl(\widehat{\mathcal O}_{1,\kappa}\mathcal T^{n_1}
       \cdots
       \widehat{\mathcal O}_{s,\kappa}\mathcal T^{n_s}\bigr)}
{\operatorname{Tr}_{\mathrm{physical}}\mathcal T^{N_t}},
\qquad \sum_{j=1}^s n_j=N_t.
\tag{23}
$$

Distinct insertion times have positive gaps. Products at one time must first be combined inside the exact local map (4); this retains the contact terms. Each insertion is gauge invariant, so every factor in (23) preserves the physical subspace. Fermionic parity is retained in the prescribed ordering.

Schatten Hölder inequality on that same physical Hilbert space gives

$$
\boxed{
\left|\frac{
\operatorname{Tr}_{\mathrm{physical}}
 (\widehat{\mathcal O}_{1,\kappa}\mathcal T^{n_1}
       \cdots\widehat{\mathcal O}_{s,\kappa}\mathcal T^{n_s})}
{\operatorname{Tr}_{\mathrm{physical}}\mathcal T^{N_t}}
\right|
\le\prod_{j=1}^s\|\widehat{\mathcal O}_{j,\kappa}\|.
}
\tag{24}
$$

For a positive gap `n_j`, use Schatten exponent `N_t/n_j`. Its norm factor is `(Tr_physical T^(N_t))^(n_j/N_t)`. Their product is exactly the denominator in (24). A zero gap uses operator norm. Thus there is no unbounded ratio of full-Hilbert and physical partition functions. Combining (18) and (24) proves volume-uniform bounds for every specified physical local source coefficient, at fixed lattice spacing.

## 6. An actual selfadjoint finite-volume Hamiltonian

For this subsection take the ordinary Wilson plaquette weight with `beta>0` and `0<kappa<1/6`. It is strictly positive on the entire compact link space. Every character coefficient is strictly positive: in `exp[(beta/2)chi_1]`, the term of degree `n` already contributes `(beta/2)^n/n!` to the character of highest weight `n`, and all remaining multiplicities are nonnegative. Consequently

$$
a_n\ge e^{-\beta}\frac{(\beta/2)^n}{n!}>0.
\tag{25}
$$

The gauge convolution operator is injective. At each fixed finite volume, `v F_kappa` is continuous and strictly positive on a compact space; its least eigenvalue has a positive minimum. Thus `M_g` is boundedly invertible. It follows that `T=M_g K M_g` is injective. Its restriction to the invariant physical subspace is injective as well.

Let `lambda_0>0` be the largest eigenvalue **on the physical subspace**. The positive compact operator has a complete orthonormal eigenbasis there with eigenvalues `lambda_j>0`, and `lambda_j` tends to zero if the space is infinite dimensional. For temporal spacing `a_t>0`, define the Hamiltonian by

$$
H\Omega_j=\frac1{a_t}\log\frac{\lambda_0}{\lambda_j}\,\Omega_j,
\tag{26}
$$

on the dense domain where the squared energy-weighted coefficients are summable. This defines a nonnegative selfadjoint operator, and

$$
e^{-a_tH}=\mathcal T/\lambda_0.
\tag{27}
$$

The subtraction fixing its lowest energy to zero is an additive energy normalization. It is not a proof of an unbroken supersymmetric vacuum. Functional calculus gives unitary real-time evolution, but no assertion of relativistic locality or a continuum limit is made.

The largest physical eigenvalue has finite multiplicity. Let `Omega_1,...,Omega_m` be an orthonormal basis of that eigenspace. The zero-temperature limit of the normalized physical thermal functionals is the equal-weight ground-state functional

$$
\lim_{N_t\to\infty}
\frac{\operatorname{Tr}_{\mathrm{physical}}
 (\mathcal O e^{-N_ta_tH})}
{\operatorname{Tr}_{\mathrm{physical}}e^{-N_ta_tH}}
=\frac1m\sum_{j=1}^m\langle\Omega_j,\mathcal O\Omega_j\rangle
\tag{28}
$$

for every bounded physical operator. To see convergence quantitatively, let `lambda_*<lambda_0` be the next distinct physical eigenvalue, or zero if none remains. For `N_t>=1`, the total excited weight is at most

$$
\left(\frac{\lambda_*}{\lambda_0}\right)^{N_t-1}
\left(\frac{\operatorname{Tr}_{\mathrm{physical}}\mathcal T}
{\lambda_0}-m\right).
\tag{29}
$$

The error in (28) is at most twice `||O||` times this quantity divided by `m`. These constants are finite-volume constants, and no volume-uniform spectral gap is claimed.

Ground-state Euclidean words satisfy the same product norm bounds because each `e^{-n a_tH}` is a contraction. Reflection of a positive-time word reverses the operator order and takes adjoints, so its reflected-square expectation is a sum of squared Hilbert-space norms with the positive weights `1/m`. This gives positive finite-cutoff Euclidean reconstruction for the represented physical observable algebra. It does not supply unbounded electric-field estimates, continuum composite renormalization, or the supercharge domain bounds required for the target supersymmetry algebra.

## 7. A fixed-spacing infinite-spacetime subsequential functional

Keep the ordinary Wilson weight with fixed `beta>0`, fixed `0<kappa<1/6`, and fixed positive spatial and temporal lattice spacings. The companion `wilson_source_locality.md` proves two additional facts used here: the half-conjugated fermions have exponential spatial decay uniform in volume and gauge background, and they are uniform norm limits of finite-range operators depending only on the corresponding finite set of gauge links. Thus the exact images (9) are consistent elements of the norm-completed bounded algebra generated by continuous functions of finitely many spatial links and finitely many canonical fermion operators. Use its gauge-invariant subalgebra.

This algebra is separable: each finite-link continuous-function algebra and each finite fermion algebra is separable, and there are countably many finite spatial regions. Choose a countable norm-dense set of physical operators. The set of its finite words at integer Euclidean times is also countable.

On each periodic spatial box, use the equal-weight physical ground-state functional in (28). For an ordered integer-time word, its correlation is the ground-state average of the inserted operators separated by the contractions `e^(-n a_t H)`. Every word is bounded in absolute value by the product of its insertion norms, independently of the spatial volume. The source norms needed here are furnished by (18) and the companion locality proof, including their uniform finite-range approximation.

Successive extraction for the countable collection of words, followed by diagonal selection, gives a single increasing spatial-volume sequence on which all such correlations converge. The telescoping bound for a product of bounded insertions extends these limits uniquely to every word of the completed physical algebra. Uniform finite-range approximation ensures that the extension agrees with the finite-volume exact source maps rather than merely with a pointwise choice of gauge-background coefficients.

The limiting functional has the following proved properties.

1. It is normalized. Its time-zero restriction is a positive state on the stated gauge-invariant bounded algebra.
2. All ordered integer-time correlations exist along the same subsequence and obey the product norm bounds, hence also (18) and (24) for the corresponding bare source polynomials.
3. Spatial translations and the spatial point-group symmetries pass to the limit. At finite volume they commute with the transfer operator and preserve the equal-weight ground-state functional. Any fixed finite translation of a fixed local approximation is represented correctly on every sufficiently large periodic box.
4. Discrete Euclidean time translation invariance passes to the limit. Each finite-volume ground-state word depends only on the time differences, because the external ground vectors have energy zero.
5. Reflection positivity holds for every finite linear combination of positive-time words and their reflected adjoints. At finite volume the quadratic form is an equal-weight sum of squared Hilbert-space norms; it remains nonnegative on taking the common limit and then the norm completion. The canonical fermionic ordering and the reflected reversal are retained.

There is also a positive contractive one-step time action in the reconstructed Euclidean Hilbert space. Indeed, for every positive-time word vector in every finite volume, advancing that vector by one time step is multiplication by `e^(-a_t H)`, whose norm is at most one and whose quadratic form is nonnegative. Both inequalities pass to the limiting reflected forms. They therefore define a nonnegative selfadjoint contraction on the completion of the limiting word vectors, after identifying zero-norm vectors.

This last action can have a kernel in the infinite-volume limit. Its injectivity, a strongly continuous infinite-volume real-time group, and a Hamiltonian logarithm on the entire reconstructed space are not asserted. No uniqueness, clustering, mass gap, continuum rotational invariance, or nontrivial interacting continuum limit is obtained from this compactness argument. What is established is a normalized, physical, source-inclusive Euclidean theory on the fixed lattice, with all integer-time correlations and positive discrete time evolution along a common spatial subsequence.

## 8. Exact finite checks and limitations

`verify_physical_sources.py` performs thirty source-coefficient comparisons on one, two and three time slices with noncommuting spatial links and a nontrivial temporal gauge holonomy. Full complementary Majorana Pfaffians are compared with the Fock expressions for both antiperiodic ordinary trace and periodic fermion-parity trace. Odd insertions at distinct times and coincident insertions are included. A periodic background with zero vacuum Pfaffian has a twelve-field coefficient exactly `-1/4096`, recovered identically by the Fock expression. No inverse of that singular Majorana matrix is used.

The same script checks all twelve Nambu conjugation identities against full sixty-four-dimensional Fock matrices and records twenty-four positive exact leading principal minors certifying `1/112<S<112` at `kappa=1/8`. Its complete output is `physical_sources_certificate.json`. The independent `verify_source_signs.py` checks every source monomial in a three-time one-mode model and a two-time two-mode model with complex non-diagonal `B` and nonzero pairing; it constructs the graded coherent kernel directly. These are exact arithmetic checks of distinct implementations. They do not replace the general proofs above.

The substantive new uniform estimate is (18), followed by the normalized physical bound (24). It controls all fixed-degree bare fermionic source coefficients at fixed cutoff without dividing by a background Pfaffian. A physical four-dimensional gluino carries its lattice-spacing normalization; this estimate alone gives no uniform bound after taking that normalization and removing the cutoff. In particular, finite-volume Hamiltonians, fixed-cutoff source bounds, and subsequential spatial limits must not be reported as an interacting continuum construction.
