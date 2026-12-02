# A complete Gaussian-slice transfer does not by itself dominate differentiated sources by elementary CAR rows

## Claim and source scope

Human operator: Li Botao. Stronger transfer-architecture idea: OpenAI ChatGPT, GPT-6 Astra Pro, `/root`. Derivation and author replay: the same system, `/root/signed_source`. Distinct internal AI mathematical/source review: `/root/negative_bridge`. Current-main input is `496b64b7c802cf87e13431a8b22630ea45a352a2`; the scientific source pins are listed below and in `gaussian_slice_source_comparison_sources.json`.

This note refutes a universal relative-source lemma using a **consistent positive Gaussian-slice transfer**, its exact complete source map, all occupation states, all elementary CAR rows and their adjoints, both thermal arcs and the same ordinary partition function. Its bosonic coordinate has two values, and it has three complete canonical fermion modes. It is not the SU(2) Wilson theory, does not satisfy its geometric hypotheses, and is not a no-go theorem for its current comparison or for supersymmetric Yang–Mills.

The exact canonical density and source map are those in [the original complete source theorem][source] and [its canonical-normalization note][canonical]. The density, kernel and marked insertion below are related by that same construction; an independent arbitrary outer transfer is not used.

The relevant original gap is visible in [the current-plane theorem][plane], equation (5): the electric current contains

\[
\frac1\beta\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
\{D_i^j,vF_m^{\rm can}[\lambda_b^j(x)]\}.
\tag{1}
\]

Its differentiated complete density generates higher odd source degrees. The counterexample prevents bounding each such mark by elementary propagated rows using only the CAR and a volume-independent one-slice density bound. It does not rule out a comparison using the complete ordered sum (1), its Wilson geometry and its actual thermal states.

The November source [Calibration.lean][calibration], lines 99–105 and 167–171, reads the actual marked-to-unmarked ratio and requires transport of that marked density. Those are the source definitions retained here. They supply no theorem identifying a differentiated density with an elementary source plane. No Lean build or imported Majorana construction theorem is asserted.

## 1. Full bosonic and fermionic slice

Use the two-valued bosonic coordinate `g=0,1` with uniform measure, and the complete three-mode Fock space with the ordered occupation basis

\[
|0\rangle,\ |1\rangle,\ |2\rangle,\ |12\rangle,
|3\rangle,\ |13\rangle,\ |23\rangle,\ |123\rangle.
\tag{2}
\]

The increasing creation order fixes all fermionic signs. The finite one-particle matrices, positive bosonic weights and normalized scalar kernel are

\[
B_0=4I_3,\qquad B_1=\frac14I_3,\qquad
v_0=\frac1{64},\quad v_1=1,\qquad
K=\begin{pmatrix}3/4&1/4\\1/4&3/4\end{pmatrix}.
\tag{3}
\]

The displayed kernel matrix acts in the orthonormal coordinate basis. Its two eigenvalues are `1` and `1/2`, so no bosonic sector is deleted. Initially `A_can=0`. For a scalar one-particle matrix `B=bI_3`, the exact complete canonical density is

\[
F_b=\det B\,\Gamma(B^{-1}),\qquad
F_b|S\rangle=b^{3-|S|}|S\rangle.
\tag{4}
\]

In particular all eight fermionic states are retained and every density is strictly positive. The density eigenvalues are between `1/64` and `64`, uniformly in the thermal period.

Take the original positive-transfer construction

\[
M_g=(v_gF_{B_g})^{1/2},\qquad T=MKM.
\tag{5}
\]

On an occupation state with `n` occupied modes,

\[
M_0=2^{-n},\qquad M_1=2^{n-3},\qquad
T_n=\frac1{256}
\begin{cases}
\begin{pmatrix}192&8\\8&3\end{pmatrix},&n=0,\\
\begin{pmatrix}48&8\\8&12\end{pmatrix},&n=1,\\
\begin{pmatrix}12&8\\8&48\end{pmatrix},&n=2,\\
\begin{pmatrix}3&8\\8&192\end{pmatrix},&n=3.
\end{cases}
\tag{6}
\]

Equivalently its diagonal entries are `(3/4)4^(-n)` and `(3/4)4^(n-3)`, and its off-diagonal entry is `1/32`. The same block occurs for every occupation of the indicated size. Thus (6) acts on all sixteen states of the boson–fermion slice. Since `K>0` and `M` is invertible, `T>0`; its ordinary thermal trace is positive at every period. Fermion parity is preserved.

## 2. Faithful elementary and differentiated source maps

For canonical coherent overlap one, the full source map gives

\[
F_b[\psi_i]=c_iF_b,\qquad
F_b[\bar\psi_i]=F_bc_i^\dagger.
\tag{7}
\]

Normalizing with the same full density yields all six elementary rows

\[
\widehat\psi_i=Hc_i,\qquad
\widehat{\bar\psi_i}=Hc_i^\dagger,\qquad
H=\operatorname{diag}(1/2,2),\qquad i=1,2,3.
\tag{8}
\]

The two entries of `H` act on the bosonic coordinate. All output rows and all reflected adjoints will be included.

Now vary the actual canonical pairing matrix by `A_(23)=s`, `A_(32)=-s`. The complete positive Gaussian density at each of the two values of `b` is

\[
F_{b,s}=e^{-s c_2c_3}F_b e^{-s(c_2c_3)^\dagger}.
\tag{9}
\]

Both exponentials are finite nilpotent polynomials and are mutually adjoint. Their inverses exist for every real `s`, so (9) remains strictly positive and retains every state. The elementary raw source is still exactly `F_(b,s)[psi_1]=c_1F_(b,s)`. Its true differentiated density mark, with the base density's two normalizing halves, is

\[
\begin{aligned}
F_b^{-1/2}\left.\frac{d}{ds}F_{b,s}[\psi_1]\right|_{s=0}F_b^{-1/2}
&=F_b^{-1/2}
\left[-c_1c_2c_3F_b+c_1F_bc_2^\dagger c_3^\dagger\right]F_b^{-1/2}\\
&=b^{-3/2}\left[-c_1c_2c_3+c_1c_2^\dagger c_3^\dagger\right].
\end{aligned}
\tag{10}
\]

Both terms in (10) are required by the full Gaussian pairing derivative. In the original Grassmann source map they are the complete coefficient of

\[
-\psi_1\psi_2\psi_3+\psi_1\bar\psi_2\bar\psi_3.
\tag{11}
\]

No product of separately mapped fields replaces that source polynomial. All coincident signs are fixed by the complete map (7). Directly in the full occupation basis,

\[
-c_1c_2c_3+c_1c_2^\dagger c_3^\dagger
=|0\rangle\langle123|+|23\rangle\langle1|.
\tag{12}
\]

Denote the base-normalized marked source (10) by `R` within this fixture, and retain its full adjoint as well. On the bosonic coordinate its coefficient is `H^3=diag(1/8,8)`. This is a derivative of the same family of Gaussian densities used in the transfer (5), evaluated at the base point `s=0`.

**The two normalization operations are different.** The derivative in (10) freezes the two halves at `F_b`. If the halves are differentiated as well, the complete normalized elementary field is constant in this example:

\[
F_{b,s}^{-1/2}F_{b,s}[\psi_1]F_{b,s}^{-1/2}
=b^{-1/2}c_1.
\tag{13}
\]

Indeed the pairing of modes two and three is even and commutes with both mode-one operators. The density factors into a mode-one Gaussian and a positive two-mode Gaussian; the latter cancels exactly between the two halves. Thus the derivative of (13) is zero. That zero cannot replace the nonzero marked derivative (10), and (10) cannot replace the complete ordered electric expression (1).

## 3. Complete transfer spectrum and source selection

The two largest eigenvalues of `T` coincide. One belongs to occupation zero and the other to occupation three. Their common value is

\[
\lambda_0=\frac{195+\sqrt{35977}}{512}\ge\frac34.
\tag{14}
\]

The two eigenvalues in each of the occupation-one and occupation-two blocks are

\[
\frac{15+\sqrt{97}}{128},\qquad
\frac{15-\sqrt{97}}{128}.
\tag{15}
\]

The largest is at most the maximum row sum `7/32`. The lower eigenvalue in each of the occupation-zero and occupation-three blocks is at most the smaller diagonal entry `3/256`. Hence every eigenvalue other than the two copies in (14) is positive and at most `7/32`. After division by `lambda_0`, all fourteen remaining eigenvalues are at most `7/24`.

Let `P` denote the full two-dimensional top spectral projector. Every elementary source in (8) changes the occupation by one, so

\[
P\widehat\psi_iP=P\widehat{\bar\psi_i}P=0,
\qquad i=1,2,3.
\tag{16}
\]

This is a property of all elementary rows; no row has been omitted. If the positive normalized top eigenvector of `T_0` is `(a,b)`, the top eigenvector of `T_3` is `(b,a)`. The two-by-two eigenvector formula in (6) gives

\[
ab=\frac8{\sqrt{35977}}.
\tag{17}
\]

The complete marked source has the top-to-top matrix element

\[
(a,b)\begin{pmatrix}1/8&0\\0&8\end{pmatrix}
\begin{pmatrix}b\\a\end{pmatrix}
=\frac{65}{8}ab=\frac{65}{\sqrt{35977}}.
\tag{18}
\]

Its adjoint gives the reversed matrix element. Therefore

\[
\operatorname{Tr}(PR^\dagger PR+PRPR^\dagger)
=\frac{8450}{35977}>0.
\tag{19}
\]

The second transition in (12) is retained in all full thermal calculations; it adds a nonnegative contribution and is not needed for this lower bound.

## 4. Exact relative obstruction with both arcs and the same partition

For every `N>t>0`, each summand in the spectral expansion of

\[
\operatorname{Tr}(T^{N-t}X^\dagger T^tX)
\tag{20}
\]

is a nonnegative eigenvalue weight times a squared matrix element. Retaining the two top-state terms in (19) gives

\[
\operatorname{Tr}(T^{N-t}R^\dagger T^tR
                 +T^{N-t}R T^tR^\dagger)
\ge\frac{8450}{35977}\lambda_0^N.
\tag{21}
\]

For the sum of all six elementary rows, the CAR give the exact full-slice identity

\[
\sum_{i=1}^3
(\widehat\psi_i^\dagger\widehat\psi_i
+\widehat{\bar\psi_i}^{\dagger}\widehat{\bar\psi_i})
=3H^2\otimes I_8.
\tag{22}
\]

Its full trace is `3(1/4+4)8=102`. The trace on the top subspace is `3(1/4+4)=51/4`: the diagonal bosonic weights of the swapped top eigenvectors sum to one at each bosonic value. Since the top-to-top contribution vanishes by (16), the four top/complement coefficients are exactly

\[
0,\qquad\frac{51}{4},\qquad\frac{51}{4},\qquad\frac{153}{2}.
\tag{23}
\]

Use the excited spectral bound `7/24` on each complement arc. This proves

\[
\begin{aligned}
&\sum_{i=1}^3\operatorname{Tr}\left(
T^{N-t}\widehat\psi_i^\dagger T^t\widehat\psi_i
+T^{N-t}\widehat{\bar\psi_i}^{\dagger}
       T^t\widehat{\bar\psi_i}\right)\\
&\quad\le\lambda_0^N\left[
\frac{51}{4}\left(\frac7{24}\right)^t
+\frac{51}{4}\left(\frac7{24}\right)^{N-t}
+\frac{153}{2}\left(\frac7{24}\right)^N\right].
\end{aligned}
\tag{24}
\]

For `3 | N`, `N>=36`, `t=N/3`, the bracket in (24) is at most `102(7/24)^(N/3)`. The ratio of the complete marked expression (21) to the complete elementary expression (24) is consequently at least

\[
\boxed{\frac{4225}{1834827}\left(\frac{24}{7}\right)^{N/3}.}
\tag{25}
\]

The lower bound diverges along those periods. The model, all sixteen states, both Gaussian densities, every source coefficient and the strictly positive transfer remain fixed while `N` varies.

Both expressions may be divided by the **same** complete ordinary partition

\[
Z_N=\operatorname{Tr}T^N
=2\operatorname{Tr}T_0^N+6\operatorname{Tr}T_1^N>0.
\tag{26}
\]

Their ratio (25) is unchanged. No vacuum denominator is replaced by an absolute determinant, and no full/physical partition ratio is introduced. In this auxiliary finite model there is no additional Gauss-law restriction. Fermion parity is preserved, and both reflected orientations were explicitly included.

## 5. Consequence for the proposed local comparison

The complete absolute normalized-source estimate remains valid. In particular `||R||=8` and the ordinary trace Hölder bound controls each normalized two-source word by `64`. The elementary normalized thermal readings tend to zero on the long arcs, while the complete differentiated-density mark has a nonzero top-sector contribution. Those facts are compatible.

Thus the complete Gaussian source map, positive scalar kernel, strictly positive canonical density, all elementary CAR rows and ordinary positive thermal normalization do **not** imply a period-uniform relative bound for every differentiated density source. This remains false even when the transfer is constructed from the very density furnishing that source.

The selection in (16) also holds for any fixed finite collection of linear CAR rows with bounded bosonic operator coefficients: each still changes the occupation by one and cannot connect occupation zero with occupation three. Its finite sum of full Hilbert–Schmidt squares replaces the constant `102`. The original electric current already contains higher density terms and has not been identified with that linear frame. The auxiliary transfer's degenerate top pair is allowed by the abstract premises; it is not asserted to describe the Wilson spectrum.

For the original Wilson problem, a valid result still has to use additional information linking the complete electric/curvature/fermion derivative combination to its own propagated current Gram. A comparison could survive through a cancellation in the full ordered residual, a source-specific spectral identity or an actual Wilson-measure estimate. This fixture refutes none of those additional possibilities. It neither evaluates the original negative Ward numerator nor changes B08, C14, C18 or any score.

## 6. Exact verification and distinct review

Run `python -I -B verify_gaussian_slice_source_comparison.py`. The author verifier uses integers, rational numbers and an exact two-dimensional quadratic field for the top projector; no floating-point assertion is used. It reconstructs the full source maps and all sixteen transfer states; verifies the original Gaussian factorization, pairing derivative and both terms in (10); verifies the characteristic-polynomial and spectral budgets; and checks the complete two-arc trace through direct finite matrix multiplication. With `--source-cache inputs`, the recorded author run additionally checks all four exact source blobs listed in the manifest and passes **191 assertions**. The source cache contains the independently fetched immutable inputs; it is not an additional scientific premise. Finite checks support the algebra. The unbounded sequence is proved by (14)–(25), not inferred from sampled periods.

The independent review reconstructs the matrices and source marks separately. No SU(2) quadrature, gauge-mode truncation, original Wilson counterexample, Lean certification or new scoring claim is included.

[source]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/74550a0e38db543b07de0ee34fc4efd85aec0222/n1/research/cliff40_20261126/15/b08_signal/determinant/sources/source_transfer_theorem.md
[canonical]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/stage35_followup_20261124/sources/signed_mass_transfer_boundary.md
[plane]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/175d1825003cf957dd692fd52cec038b13e402d8/n1/research/november_b08_ward_sign_20261202/negative_mass_source_plane_coercivity.md
[calibration]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean
