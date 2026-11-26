# A positive one-Majorana transfer operator and normalization on every open slab

**24 November 2026.** This note concerns the Wilson gauge-and-one-adjoint-Majorana regulator. It does not concern the native blocked-gluino regulator, does not claim exact lattice supersymmetry, and does not locate an interacting massless trajectory. It extends the [dyadic-slab normalization result at dd40dd2cf16359a2d37e3fa16a2da7d1ccc0a7a8](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dd40dd2cf16359a2d37e3fa16a2da7d1ccc0a7a8/n1/research/ultraviolet_20261123/dyadic_majorana_normalization.md) by constructing the positive transfer operator directly for one Majorana field. The underlying [reflection convention at 7dd2f9a1126e1532cb0ecde08b77e271f8076fa1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7dd2f9a1126e1532cb0ecde08b77e271f8076fa1/n1/research/continuum_20261123/wilson_majorana_reflection.md) is a separate earlier contribution; these pinned inputs were not merged into main when this work began.

## 1. Statement

Keep a finite periodic spatial lattice with `V_s` sites and `3 V_s` positively oriented spatial bonds. Let `N_t` be any positive integer. Temporal ends are open, and all temporal hoppings and plaquettes leaving the slab are omitted. Integrate every gauge link with normalized Haar measure.

Use a continuous nonnegative SU(2) class plaquette weight `W`, positive on a neighborhood of the identity, with absolutely uniformly convergent character expansion and nonnegative coefficients. This includes the Wilson weight and the smooth admissible autocorrelation weight of the earlier reflection proof. Its trivial-character coefficient is

\[
a_0=\int_{SU(2)}W(U)\,\mathrm dU>0.
\]

The Wilson parameter is one. The hopping parameter is `kappa`. All gluino hoppings are in the real three-dimensional adjoint representation. Choose the Berezin orientation for which the zero-hopping partition function is positive. On even slabs this agrees with the previous reflection-compatible orientation. Let `Z_(N_t)` be the resulting partition function, and let `Z_(g,1)` be the one-time-slice pure-gauge partition function.

**Theorem.** For every positive integer `N_t` and `0 <= kappa < 1/6`,

\[
\boxed{
Z_{N_t}\ge
a_0^{3V_s(N_t-1)}Z_1^{N_t}
\ge
a_0^{3V_s(N_t-1)}(Z_{g,1})^{N_t}
(1-6\kappa)^{6V_sN_t}>0.
}
\tag{1}
\]

At `kappa=1/6`, the first inequality remains valid and `Z_1>0`; hence `Z_(N_t)>0` for every `N_t`. The second lower bound in (1) becomes zero and is not used to prove endpoint strictness.

For `0<kappa<1/6`, there is an explicit bounded positive selfadjoint one-step operator on the gauge-link Hilbert space tensored with the Fock space of `6 V_s` complex fermion modes. It reproduces every open-slab partition function with the same boundary vector. Its nonnegative endpoint limit also exists. This is a single-regulator statement; none of its properties are imported from the blocked-gluino regulator.

## 2. Converting one Majorana field to coherent variables

The following calculation fixes all spinor signs. Use Hermitian Euclidean spin matrices with temporal matrix `gamma_0=diag(1,1,-1,-1)`. Let `epsilon` be the real antisymmetric two-spinor tensor with `epsilon_(12)=1`. For the Pauli matrices `sigma_i`, choose

\[
\gamma_i=
\begin{pmatrix}0&\mathrm i\sigma_i\\-\mathrm i\sigma_i&0\end{pmatrix},
\qquad
C=\begin{pmatrix}0&\epsilon\\\epsilon&0\end{pmatrix}.
\tag{2}
\]

Then `C^T=-C`, `det C=1` and `C gamma_mu=-gamma_mu^T C`. A Majorana integration variable is a pair of independent two-spinor Grassmann columns, written `chi=(u,v)^T`. Define the coherent column and row by

\[
\psi=v,\qquad \bar\psi=u^T\epsilon.
\tag{3}
\]

There are `6 V_s` entries in each coherent row or column, preserving one four-component Majorana field, not doubling it into a Dirac field. The bar in (3) denotes the independent Grassmann row; it is not a reality condition on integration variables.

On one spatial slice, the real unitary covariant shifts are `T_i`. The spin-independent spatial Wilson matrix and the antisymmetric pairing matrix are

\[
\begin{aligned}
B&=1-\kappa\sum_{i=1}^3(T_i+T_i^\dagger),\\
A&=\mathrm i\kappa\sum_{i=1}^3
              (\epsilon\sigma_i)(T_i-T_i^\dagger).
\end{aligned}
\tag{4}
\]

In `B`, the identity on the two-spinor index is understood. The adjoint shifts are real, so the adjoint is their transpose. The products `epsilon sigma_i` are symmetric. Therefore `A^T=-A`, and the one-slice Majorana quadratic form is exactly

\[
\frac12\chi^T C D_3\chi
=\bar\psi B\psi
 +\frac12\psi^T A\psi
 +\frac12\bar\psi A^\dagger\bar\psi^T.
\tag{5}
\]

For example, the upper Majorana block is `-i kappa epsilon sigma_i (T_i-T_i^T)`. Substitution of `u=epsilon bar(psi)^T` changes its coefficient to `-i kappa sigma_i epsilon (T_i-T_i^T)=A^dagger`. This is the sign which makes the two pairing terms adjoints.

Open temporal ends permit temporal gauge fixing: recursively transform the sites on each temporal chain, change the spatial links and gluino variables with the same transformations, and then integrate the temporal links. Normalized Haar invariance and determinant one of each adjoint Grassmann change make those integrals exactly one. No temporal holonomy remains.

The two directed temporal Majorana hoppings then combine into

\[
\frac12\bigl(\chi_t^T C[-\kappa(1-\gamma_0)]\chi_{t+1}
 +\chi_{t+1}^T C[-\kappa(1+\gamma_0)]\chi_t\bigr)
=-2\kappa\bar\psi_t\psi_{t+1}.
\tag{6}
\]

The complete fermion density on the open slab is consequently

\[
\prod_{t=1}^{N_t}
 e^{-\bar\psi_tB_t\psi_t
    -\psi_t^TA_t\psi_t/2
    -\bar\psi_tA_t^\dagger\bar\psi_t^T/2}
\prod_{t=1}^{N_t-1}e^{2\kappa\bar\psi_t\psi_{t+1}}.
\tag{7}
\]

The coherent Berezin convention is `integral exp(-bar(psi) psi)=1`. Under the fixed linear change (3), this differs from the canonical Majorana order by `(-1)^(V_s N_t)`. Equivalently, `Pf(C)=-1`, repeated once per adjoint color and site. The orientation stipulated in Section 1 absorbs exactly this fixed sign. It cannot depend on the gauge field or on `kappa`.

## 3. A positive local fermionic operator

Let `c` be the column of `6 V_s` fermion annihilation operators, with `c_i c_j^dagger+c_j^dagger c_i=delta_(ij)`, and let `|0>` be their normalized vacuum. The fermion Fock space is the exterior algebra of the one-particle space. For a positive one-particle matrix `M`, its second quantization acts as `1` on the vacuum and as the exterior power of `M` on each fixed particle-number subspace. Denote this operator by `Gamma(M)`; it is strictly positive if `M` is strictly positive.

Coherent vectors obey `c|psi>=psi|psi>`, `<bar(psi)|c^dagger=<bar(psi)|bar(psi)`, and `<bar(psi)|psi'>=exp(bar(psi)psi')`. The elementary finite-dimensional Gaussian identity is

\[
\int[\mathrm d\bar\psi\,\mathrm d\psi]\,
 e^{-\bar\psi B\psi}\,
 |\sqrt{2\kappa}\psi\rangle
 \langle\sqrt{2\kappa}\bar\psi|
 =\det B\;\Gamma(2\kappa B^{-1}).
\tag{8}
\]

To check (8) without any determinant square root, diagonalize the positive Hermitian matrix `B` by a unitary change of coherent variables and their contragredient rows. The Berezin Jacobians cancel. For a single eigenvalue `b>0`, the integral gives `b` on the empty state and `2 kappa` on the occupied state. Taking their tensor product gives exactly the right side. This proves (8) on every exterior degree.

The coefficient `2 kappa` in the coherent overlap reproduces (6). Since an even annihilation polynomial acts on a coherent ket by the same Grassmann polynomial, and likewise on a coherent bra by its adjoint, the full local integral (including the pairing terms) is

\[
\begin{aligned}
F_\kappa(U)
&=\int[\mathrm d\bar\psi\,\mathrm d\psi]\,
 e^{-\bar\psi B\psi-\psi^TA\psi/2
                     -\bar\psi A^\dagger\bar\psi^T/2}
 |\sqrt{2\kappa}\psi\rangle
 \langle\sqrt{2\kappa}\bar\psi|\\
&=\exp\!\left[-\frac{c^TAc}{4\kappa}\right]
 \det B\;\Gamma(2\kappa B^{-1})
 \exp\!\left[-\frac{c^\dagger A^\dagger(c^\dagger)^T}{4\kappa}\right].
\end{aligned}
\tag{9}
\]

Here `U` means the entire spatial link configuration of one slice. The two exponentials are finite polynomials in annihilation or creation operators and are adjoints of one another. Each is invertible. The spatial shifts give

\[
B\ge(1-6\kappa)1.
\tag{10}
\]

For `0<kappa<1/6`, (9) is therefore a congruence of a strictly positive operator and hence is strictly positive. This proves positivity for one Majorana field directly. A positive Dirac determinant and an unspecified choice of its square root would not prove (9).

The first line of (9) also shows that every matrix entry is a polynomial in `kappa` and in the link matrices: the total coherent degree is even, so only integer powers of `2 kappa` occur. Thus `F_kappa(U)` has a continuous limit at `kappa=0` and at `kappa=1/6`, uniformly over the compact link space. At zero it is `|0><0|`. At the upper endpoint it is nonnegative. It is the complete polynomial operator which is continued; the factors containing `B^(-1)` are not separately continued.

## 4. The gauge operator and the exact boundary vector

Let `v(U)` be the product of the spatial plaquette weights on one time slice. In temporal gauge, the product of all time-spatial plaquettes between two consecutive slices is

\[
K(U,V)=\prod_{\ell\ \mathrm{spatial\ bond}}
                  W(U_\ell^{-1}V_\ell).
\tag{11}
\]

Each positive character coefficient gives a nonnegative convolution eigenvalue. Thus (11) is the kernel of a bounded positive selfadjoint integral operator on the spatial-link Hilbert space. It acts as the identity on the fermion Fock factor. More explicitly, for any Fock-valued square-integrable function `f`, the trivial-character term and the nonnegative remaining terms give

\[
\int\!\mathrm dU\,\mathrm dV\,
 \langle f(U),K(U,V)f(V)\rangle
\ge a_0^{3V_s}\left\|\int f(U)\,\mathrm dU\right\|^2.
\tag{12}
\]

This is a direct integral inequality; no gauge-field truncation or replacement of the joint Majorana density is made.

On the Hilbert space `L^2(SU(2)^(3V_s),dU)` tensored with the Fock space, define the bounded multiplication operator and the boundary vector by

\[
M(U)=\bigl[v(U)F_\kappa(U)\bigr]^{1/2},
\qquad b(U)=M(U)|0\rangle.
\tag{13}
\]

The square root in (13) is the unique nonnegative square root of an already proved nonnegative finite-dimensional Fock operator. It is not a square root of a Dirac determinant or a prescription for a Pfaffian sign. Define the full one-step operator by

\[
\mathcal T=M K M.
\tag{14}
\]

For every Hilbert-space vector `f`, its quadratic form equals the left side of (12) with `f` replaced by `Mf`; therefore `T` is bounded, selfadjoint and nonnegative. Both `M` and `b` may vanish outside the support of the smooth admissible weight, which does not affect this argument.

Multiplying the coherent outer products in the first line of (9) generates every hopping factor in (7), while their external vacuum overlaps are one. Inserting every spatial and temporal gauge factor therefore proves the exact equality

\[
\boxed{Z_{N_t}=\langle b,\mathcal T^{N_t-1}b\rangle.}
\tag{15}
\]

There is no missing determinant normalization, boundary mass term, temporal twist or trace in (15). For `N_t=1`, it says `Z_1=||b||^2`. For `N_t=2`, multiplication gives exactly `v(U)v(V)K(U,V)<0|F_kappa(U)F_kappa(V)|0>`. The same multiplication proves every larger `N_t`. A fixed, non-reflected pair of gauge backgrounds can give a negative vacuum matrix element; the positive gauge integral is supplied by (12) and (14), not by pointwise Pfaffian positivity.

Time-independent spatial gauge transformations act unitarily on the link and adjoint one-particle spaces, and consequently on their exterior algebras. Equations (4), (9), (11) and (13) transform covariantly, `T` commutes with that unitary action, and `b` is invariant. Thus (15) also holds in the invariant subspace. No gauge-invariance restriction is needed for the positivity estimate itself.

## 5. The all-length lower bound

Apply (12) to `Mb=v F_kappa|0>`. Taking the vacuum component after the integral gives

\[
\begin{aligned}
Z_2
&\ge a_0^{3V_s}\left\|\int v(U)F_\kappa(U)|0\rangle\,\mathrm dU\right\|^2\\
&\ge a_0^{3V_s}
 \left|\int v(U)\langle0|F_\kappa(U)|0\rangle\,\mathrm dU\right|^2
=a_0^{3V_s}Z_1^2.
\end{aligned}
\tag{16}
\]

Since `T>=0`, its spectral measure in the vector `b`, normalized by `Z_1=||b||^2`, is a probability measure on the nonnegative real axis. Jensen's inequality for the scalar convex function `x^(N_t-1)` gives, for every `N_t>=2`,

\[
\frac{Z_{N_t}}{Z_1}
\ge\left(\frac{Z_2}{Z_1}\right)^{N_t-1}
\ge\bigl(a_0^{3V_s}Z_1\bigr)^{N_t-1}.
\tag{17}
\]

This is a scalar spectral-moment argument. It does not assume operator monotonicity of positive integer powers. Equations (16)--(17) give the first inequality in (1), including non-dyadic and odd lengths.

The one-slice Dirac matrix has Hermitian part at least `(1-6 kappa)1`, so each of its `12 V_s` singular values is at least `1-6 kappa`. Its Majorana Pfaffian is real and has the fixed zero-hopping sign without any zeros for `kappa<1/6`. Its absolute value is therefore at least `(1-6 kappa)^(6 V_s)`. Integrating against the nonnegative spatial gauge weight gives

\[
Z_1\ge Z_{g,1}(1-6\kappa)^{6V_s}>0.
\tag{18}
\]

This proves the second inequality in (1).

## 6. Endpoint strictness

At `kappa=1/6`, every one-slice Pfaffian has its zero-hopping sign or is zero, by continuity. For spatial periods `N_1,N_2,N_3`, choose constant spatial links

\[
U_1=e^{\mathrm i\epsilon\sigma_1},\qquad
U_2=e^{\mathrm i\epsilon\sigma_2},\qquad U_3=1,
\qquad
0<\epsilon<\frac{\pi}{\max(N_1,N_2)}.
\tag{19}
\]

Take `epsilon` sufficiently small to put all commutator plaquettes in the open region where `W>0`. The Hermitian part of `D_3` is now

\[
\frac16\sum_{i=1}^3(1-T_i)^\dagger(1-T_i).
\tag{20}
\]

A vector in its kernel must be covariantly constant. Transport around the first and second periodic cycles forces its adjoint color into two distinct rotation axes. The rotations are both nonidentity under (19), so the axes intersect only at zero. This holds for every spinor value. Thus (20) is strictly positive at this background, and on an open neighborhood of positive Haar and gauge-weight measure. The one-slice Pfaffian is nonzero there, and no cancellation of its sign is possible elsewhere. Therefore `Z_1(1/6)>0`.

At each fixed finite spatial lattice, the complete local operator in (9), `M`, `b`, `T` and the finite-slab partition functions are continuous in `kappa` at the endpoint; their boundedness is uniform in a closed parameter interval by compactness of the link space. Passing to the endpoint in the first inequality of (1) gives

\[
Z_{N_t}(1/6)\ge
a_0^{3V_s(N_t-1)} Z_1(1/6)^{N_t}>0.
\tag{21}
\]

The argument proves a positive lower bound for each fixed finite volume. It does not assert that these bounds stay nonzero in a continuum or infinite-volume limit.

For the conventional dimensionless Wilson bare mass, the normalization
of the hopping operator gives exactly

\[
a m_0=\frac1{2\kappa}-4,\qquad
\kappa_{\mathrm{free},\,m=0}=\frac18,\qquad
a m_0\big|_{\kappa=1/6}=-1.
\]

Thus the positive-transfer interval contains the free massless point
and some negative bare masses. The distance from the free massless
point to its upper endpoint is exactly `1/24`. No nonperturbative
existence or location of an interacting critical hopping parameter
is inferred from this interval.

## 7. Computational verification and scope

`verify_all_slabs.py` constructs the temporal-diagonal spin basis (2), exact rational adjoint links, the actual one-Majorana matrix for open slabs, and its Pfaffian by elimination from the last pair. Independently it constructs the fermion Fock matrices in (9). At `kappa=1/7`, `83/500`, and `1/6`, it checks their positive congruence factors and compares vacuum products against the full Majorana Pfaffian, retaining the fixed orientation sign. There are thirteen word checks, including distinct noncommuting time slices, three-slice words, and a six-slice word with a `72`-dimensional Majorana matrix. The three- and six-slice tests specifically exercise lengths which the earlier dyadic argument did not establish. The smallest checks additionally compare the square of the Pfaffian with an exact determinant. All arithmetic is exact in the Gaussian rational field; output is stored in `all_slabs_certificate.json`.

The mathematical theorem is proved by (2)--(21), not extrapolated from these finite checks. The new construction supplies finite-cutoff positivity and strict normalization for this Wilson regulator at every open temporal length. An interacting critical gluino mass, ultraviolet correlation bounds, a nontrivial continuum limit, the renormalized supercurrent and its contact algebra remain unproved. This operator has not been identified with the separate compact blocked-gluino action, and supplies no automatic transfer of that action's exact chiral identities.

An independently implemented first-pair Pfaffian and exterior-minor Fock calculation also checks non-diagonal spatial matrices and the inverse ordering in the coherent Gaussian; see [the independent review](independent_review.md).

### Prior framework

The spatial Wilson bound is the familiar one used in M. Lüscher, *Construction of a selfadjoint, strictly positive transfer matrix for Euclidean lattice gauge theories*, Commun. Math. Phys. **54** (1977), 283--292, equation (13): https://bib-pubdb1.desy.de/record/396349/files/7611148.pdf . The direct one-Majorana coherent calculation (5)--(9) is given here so that no Dirac-to-Majorana square-root inference is required.

The reflection convention and direct Majorana reflected-square framework are discussed by Y. Kikukawa and K. Usui, *Reflection Positivity of Free Overlap Fermions*, https://arxiv.org/abs/1005.3751 . Their free-overlap theorem is not being applied to an interacting Wilson kernel here.
