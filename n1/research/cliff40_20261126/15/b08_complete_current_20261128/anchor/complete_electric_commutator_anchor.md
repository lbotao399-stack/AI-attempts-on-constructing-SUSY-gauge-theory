# A quantitative anchor for the original complete current

28 November 2026. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/physical_sign_4050`.
Task `cliff40-15`, Issue 149, original Wilson–Majorana B08.3.
Input commit `a539cdbd386742764ec36ba1e963eb8bededdca7`,
tree `b35ef6f10718326a06236506beaf14146032525e`.
Status: complete author calculation; distinct scientific acceptance
review is pending.

The first circulated draft combined the later off-diagonal temporal
spinor frame with the unchanged temporal-diagonal coherent embedding.
That draft and its checks are preserved as rejected history; they
carry no accepted scientific credit. The anchor author selected
that inconsistent combination, and the coordinating author subsequently
requested a block clarification based on the same mistaken
combination. The correction below uses the original coherent frame
throughout and explicitly transports the complete spinor when comparing
with the later frame. All bounds and numerical constants are unchanged.

The coordinating author proposed the fractional-power commutator tests
and the use of the complete canonical vacuum. This note proves their
positive matrix-valued anchor, their complete polynomial coefficient
budgets and the resulting Hilbert–Schmidt lower bound. The complete
fractional inverse Wilson theorem and its canonical polynomial bound are
concurrent inputs by `/root/actual_admissibility_4050`,
with the coordinating author's canonical polynomial construction.
Source bytes and the respective authors are recorded in `source_registry.json`.

Retain \(3\mid N\), \(N\ge36\), \(|m|\le1/2592\), and \(\beta\ge4\).
The user-selected family has \(\beta=4\log N\), so it satisfies these
hypotheses at every admitted cutoff. Every original link, all
\(6N^3\) canonical fermion modes, every Fock occupation and all four
spinor outputs remain. All norms below use the original physical
Hilbert space; the subscript \(2,4\) means the square root of the
sum of the four Hilbert–Schmidt norm squares.

The resulting bound is

\[
\boxed{
\left\|K^{1/4096}J K^{1/4096}\right\|_{2,4}
\ge
\exp\!\left[-512N^3\{1+\log(1+\beta)\}\right].
}
\tag{1}
\]

Here \(J\) is the entire original middle differential expression
defined below. Equation (1) is a short-current estimate. It does not
claim a Ward numerator sign, an admissible tuned mass, or B08.3
completion.

## 1. The exact full source and its scalar commutator

Use the original canonical density \(F_m^{\rm can}\), spatial Wilson
weight \(v\), full convolution \(K\), and potential-centered transfer
\(T=MKM\), where \(M=(vF_m^{\rm can})^{1/2}\). Their canonical
Berezin factors are those of the pinned source theorem [1,2].
The original complete two-step mark is exactly [3,4]

\[
\begin{aligned}
T_{\chi_a}&=MKJ_aKM,\\
J_a
&=vF_m^{\rm can}\!\left[\sum_x\chi^B(x)\right]_a\\
&\quad+\frac1\beta\sum_{x,i,j}
(\gamma_0\gamma_i)_{ab}
\left\{D_i^j,vF_m^{\rm can}[\lambda^j(x)]_b\right\},\\
D_i^j&=L^j_{(x,i)}+R^j_{(x-e_i,i)}.
\end{aligned}
\tag{2}
\]

Repeated spinor index \(b\) is contracted, and \(a\) remains the full
original output index. Braces in (2) are the two ordered compositions.
In particular they retain the derivative of the full density and
source coefficient, including the induced cubic terms. The magnetic
term contains the full original spatial clover.

Choose \(f(U)=\operatorname{tr}_{\mathbf2}(U_p)/2\) for one original
unit spatial plaquette \(p\). It is a real gauge-invariant bounded
test function. The plaquette is not substituted for any physical
source. Since \(f\) is scalar multiplication, the complete magnetic
term commutes with it. For each electric term the exact product rule
gives

\[
\boxed{
[J_a,f]
=\frac2\beta\,v
F_m^{\rm can}\!\left[
\sum_{x,i,j}\gamma_0\gamma_i
(D_i^j f)\lambda^j(x)
\right]_a .
}
\tag{3}
\]

Both copies of \(D_i^j f\) have the same sign. All other terms in
(2) cancel inside this commutator; none is deleted from \(J\).

## 2. Complete canonical source ordering and the four-row CAR identity

Let \(\Omega\) be the normalized empty vector in the complete original
canonical Fock space. It is one physical test vector in that space,
not a replacement of the space. The exact canonical coherent map
gives [1,2]

\[
F_m^{\rm can}[\psi]=cF_m^{\rm can},\qquad
F_m^{\rm can}[\bar\psi]=F_m^{\rm can}c^\dagger.
\tag{4}
\]

The factors \((2\kappa)^{-1/2}\) in the hopping-field source map
cancel the original canonical field rescaling
\(\lambda=\sqrt{2\kappa}\,\chi\). Equation (4) therefore has no
omitted mass-dependent factor.

For a source inside brackets, its hat denotes the inherited normalized
map

\[
\widehat{\,\cdot\,}
=(F_m^{\rm can})^{-1/2}
F_m^{\rm can}[\,\cdot\,]
(F_m^{\rm can})^{-1/2}.
\tag{5}
\]

With the original convention
\(\bar\psi=u^T\epsilon\), \(\epsilon_{12}=1\), the Majorana
column is \((\epsilon\bar\psi^T,\psi)^T\).
Thus the two complete coherent blocks in (5) are mutually adjoint
up to the fixed antisymmetric tensor. The original coherent frame
in the transfer construction [5, section 2] is exactly

\[
\gamma_0=
\begin{pmatrix}I_2&0\\0&-I_2\end{pmatrix},\qquad
\gamma_i=
\begin{pmatrix}0&i\sigma_i\\-i\sigma_i&0\end{pmatrix},\qquad
C=\begin{pmatrix}0&\epsilon\\\epsilon&0\end{pmatrix}.
\tag{5a}
\]

In this frame the pointwise normalized Majorana source has adjoint
\(-C\gamma_0\) times itself, directly from the two orders in (4).
The exact Clifford identities are

\[
(C\gamma_0)^\dagger(C\gamma_0)=I_4,\qquad
(\gamma_0\gamma_i)^*C\gamma_0
=-C\gamma_0\gamma_0\gamma_i.
\tag{6}
\]

Each \(D_i^j f\) is real. Applying (4) in its stated order and then
(6) proves the following pointwise adjoint closure of the complete
electric linear source:

\[
\left(
\widehat{
\sum_{x,i,j}\gamma_0\gamma_i(D_i^jf)\lambda^j(x)
}_a\right)^\dagger
=(C\gamma_0)_{ab}
\widehat{
\sum_{x,i,j}\gamma_0\gamma_i(D_i^jf)\lambda^j(x)
}_b .
\tag{7}
\]

This is the pointwise coherent source identity used here. The full
temporal mark also includes its original Haar derivatives and temporal
reflection. Since those derivatives are skew adjoint, the complete
electric mark has the adjoint \(-C\gamma_0\) times itself. Each
magnetic bivector times the pointwise Majorana source has that same
adjoint. Thus the original entire mark obeys
\[
T_{\chi_a}^\dagger=(-C\gamma_0)_{ab}T_{\chi_b},
\tag{7a}
\]
in agreement with the pinned complete-current identity [4].
The pointwise electric identity (7) and full temporal identity (7a)
have different signs for this explicit reason.

For comparison with the later off-diagonal temporal frame, the full
constant unitary spinor change is
\[
\lambda\longmapsto
\frac{i}{\sqrt2}
\begin{pmatrix}I_2&-I_2\\I_2&I_2\end{pmatrix}\lambda .
\tag{7b}
\]
It has determinant one. It sends \(\gamma_0\) to
\(\begin{pmatrix}0&I_2\\I_2&0\end{pmatrix}\), leaves each
\(\gamma_i\) unchanged, and sends \(C\) by its inverse congruence to
\(\operatorname{diag}(\epsilon,-\epsilon)=\gamma_2\gamma_0\)
in that later frame. The complete canonical source column must be
multiplied by this same unitary matrix. In particular its coherent
blocks then contain both original annihilation and creation rows;
they are not the unchanged column
\((\epsilon F_m^{\rm can}c^\dagger,cF_m^{\rm can})^T\).
All complete four-row norms, the physical space, canonical action
and oriented Berezin normalization are preserved by (7b).

The normalized operators in (7) are linear combinations of all
original annihilation and creation operators. For any one such linear
operator the canonical anticommutation relation is

\[
\{\,\widehat{\mathcal O}_a^\dagger,\widehat{\mathcal O}_a\,\}
=\|\text{its complete canonical coefficient row}\|^2 I.
\tag{8}
\]

The unitary four-row closure (7) makes
\(\sum_a\widehat{\mathcal O}_a\widehat{\mathcal O}_a^\dagger
=\sum_a\widehat{\mathcal O}_a^\dagger\widehat{\mathcal O}_a\).
Consequently the complete sum of the latter products is exactly
one half the sum of all four coefficient-row norm squares times
the identity on the full Fock space.

For clarity about the lower bound on those coefficients, the inherited
positive matrix \(S\) of conjugation by \(F_m^{\rm can}\) acts on all
annihilation and creation operators and satisfies [1]

\[
\|S\|,\ \|S^{-1}\|
\le16\max\{(1+m)^{-1},m+7\}=16(m+7).
\tag{9}
\]

Half conjugation acts by \(S^{1/2}\) or \(S^{-1/2}\) on that entire
space. Before half conjugation, the complete annihilation block
of the electric source has squared coefficient norm

\[
2\sum_{x,i,j}|D_i^jf|^2.
\tag{10}
\]

Equation (10) follows from the full two-spinor trace
\(\operatorname{tr}(\sigma_i\sigma_k)=2\delta_{ik}\).
All spatial and color coefficients are included; the cross terms
in the three directions cancel in this trace. In this original frame,
\(\gamma_0\) is diagonal in the two coherent blocks and every
\(\gamma_0\gamma_i\) is off-diagonal. It swaps the two coherent
blocks, so the original annihilation and creation contributions
still occupy disjoint output rows.
Their respective full Nambu half-conjugations mix canonical
coefficient columns, while leaving those output rows in place.
Their row norms consequently add without interference.
The smallest singular
value of \(S^{-1/2}\) is at least \(\|S\|^{-1/2}\).
The creation block in (7) has exactly the same coefficient norm.
This estimates the complete four-row sum, without deleting either
coherent block. Equations (7)–(10) therefore give

\[
\boxed{
\sum_a
\left(
\widehat{\sum_{x,i,j}\gamma_0\gamma_i(D_i^jf)\lambda^j(x)}_a
\right)^\dagger
\widehat{\sum_{x,i,j}\gamma_0\gamma_i(D_i^jf)\lambda^j(x)}_a
\ge
\frac{\sum_{x,i,j}|D_i^jf|^2}{8(m+7)}\,I .
}
\tag{11}
\]

This operator inequality holds on the complete Fock space at every
original gauge field.

The full canonical factorization in [2] is
\[
F_m^{\rm can}
=e^{-c^TA_{\rm can}c/2}
\det B_m\,\Gamma(B_m^{-1})
e^{-c^\dagger A_{\rm can}^\dagger(c^\dagger)^T/2}.
\]
It has \(\|A_{\rm can}\|\le3\) and \(6N^3\) modes.
The norms of the full annihilation row and column are at most
\(\sqrt{6N^3}\). Hence the norm of the quadratic exponent is at most
\(9N^3\), and the inverse of each exterior exponential has norm at
most \(e^{9N^3}\). On every occupation state the middle factor is
the product of the eigenvalues of \(B_m\) over all unoccupied modes.
Since \(B_m\ge(1+m)I\ge(2591/2592)I\), the complete density obeys

\[
\boxed{
F_m^{\rm can}
\ge e^{-18N^3}(2591/2592)^{6N^3}I .
}
\tag{12}
\]

Congruence of (11) by \((F_m^{\rm can})^{1/2}\), and a second use
of (12) in the middle source norm, now imply

\[
\begin{aligned}
&\sum_a
\left\|
F_m^{\rm can}\!\left[
\sum_{x,i,j}\gamma_0\gamma_i(D_i^jf)\lambda^j(x)
\right]_a\Omega
\right\|^2\\
&\qquad\ge
\frac{e^{-36N^3}(2591/2592)^{12N^3}}{8(m+7)}
\sum_{x,i,j}|D_i^jf|^2 .
\end{aligned}
\tag{13}
\]

## 3. The entire original derivative sum for one plaquette

For a complete \(SU(2)\) plaquette, one original link derivative in
the convention \(T_j=-i\sigma_j/2\) satisfies

\[
\sum_{j=1}^3(L_e^jf)^2
=\sum_{j=1}^3(R_e^jf)^2
=\frac14(1-f^2).
\tag{14}
\]

This follows by writing the complete plaquette as
\(u_0I+i\sum_j u_j\sigma_j\), with
\(u_0^2+\sum_j u_j^2=1\): the three derivatives are the three
orthogonal tangential coordinates divided by two. Left and right
placement rotate these three coordinates and preserve their full
square sum. Inverse link orientations only change the corresponding
orthogonal rotation.

All four distinct links of the selected unit plaquette occur in the
original derivative sum. Each occurs in two slots, one as \(L_e\)
and one as \(R_b\). For \(N\ge36\), two parallel links of this unit
plaquette are separated in the transverse direction, so they never
occupy both entries of one \(D_i^j\) slot. Thus there are exactly
eight nonzero slots and no omitted cross term:

\[
\boxed{
\sum_{x,i,j}|D_i^jf|^2=2(1-f^2).
}
\tag{15}
\]

Substituting (15) into (13) yields a lower bound for the complete
four-row canonical source:

\[
\sum_a
\left\|
F_m^{\rm can}\!\left[
\sum_{x,i,j}\gamma_0\gamma_i(D_i^jf)\lambda^j(x)
\right]_a\Omega
\right\|^2
\ge
\frac{e^{-36N^3}(2591/2592)^{12N^3}}{4(m+7)}
(1-f^2).
\tag{16}
\]

## 4. An exact conditional \(SU(2)\) variance lower bound

The weight needed by the tests is \(v^3\). Condition on all original
spatial links except one link of the chosen plaquette. That link
belongs to exactly four spatial plaquettes. Its conditional Haar
density is the exponential of the scalar product of its unit quaternion
with the sum of those four staple quaternions, multiplied by \(3\beta\).
Rotate that sum to the first quaternion axis. The density is then
proportional to \(e^{\beta_{\mathrm{conditional}} u_0}\) on the full unit three-sphere, where
\(0\le\beta_{\mathrm{conditional}}\le12\beta\). The chosen plaquette trace is the scalar product of the same unit
quaternion with another unit vector.

The tilted second-moment matrix has one axial eigenvalue
\(\mathbb E_{\beta_{\mathrm{conditional}}} u_0^2\) and three equal transverse eigenvalues.
The axial eigenvalue is at least \(1/4\). Indeed the symmetric
unweighted \(u_0\) law turns the weight into \(\cosh(\beta_{\mathrm{conditional}} u_0)\),
and the covariance of the two increasing functions of \(|u_0|\),
\(u_0^2\) and \(\cosh(\beta_{\mathrm{conditional}} u_0)\), is nonnegative. The covariance
statement follows directly by integrating the product of their two
differences over two independent copies of that scalar law.
The axial eigenvalue is therefore maximal. For any distinguished
plaquette unit vector,

\[
\mathbb E_{\beta_{\mathrm{conditional}}}(1-f^2)
\ge\mathbb E_{\beta_{\mathrm{conditional}}}(1-u_0^2).
\tag{17}
\]

The marginal measure of \(u_0\) has density proportional to
\((1-u_0^2)^{1/2}\). Integration of the derivative of
\(e^{\beta_{\mathrm{conditional}} u_0}(1-u_0^2)^{3/2}\) gives

\[
\mathbb E_{\beta_{\mathrm{conditional}}}(1-u_0^2)
=\frac{3}{\beta_{\mathrm{conditional}}}\,\mathbb E_{\beta_{\mathrm{conditional}}} u_0
=\frac{3}{\beta_{\mathrm{conditional}}}\,\frac{I_2(\beta_{\mathrm{conditional}})}{I_1(\beta_{\mathrm{conditional}})} .
\tag{18}
\]

The complete Bessel series is the one in the original Wilson kernel
[6]. Its recurrence gives
\[
\frac{I_1(\beta_{\mathrm{conditional}})}{I_2(\beta_{\mathrm{conditional}})}
=\frac{4}{\beta_{\mathrm{conditional}}}+\frac{I_3(\beta_{\mathrm{conditional}})}{I_2(\beta_{\mathrm{conditional}})}
<\frac{4}{\beta_{\mathrm{conditional}}}+1.
\]
Here \(0<I_3/I_2<1\) follows from its positive integral expression
as the expectation of a variable in \((-1,1)\), obtained by
differentiating the integral for \(\beta_{\mathrm{conditional}}^{-2}I_2(\beta_{\mathrm{conditional}})\).
All formulas extend to \(\beta_{\mathrm{conditional}}=0\) by their exact limits, with
\(\mathbb E_0(1-u_0^2)=3/4\).
Consequently (17)–(18) give uniformly in every fixed choice of the
other links

\[
\mathbb E_{\beta_{\mathrm{conditional}}}(1-f^2)
\ge\frac3{\beta_{\mathrm{conditional}}+4}
\ge\frac3{4(3\beta+1)}.
\]

Integrating the unchanged conditional law and all remaining links
therefore proves

\[
\boxed{
\int dU\,v^3(1-f^2)
\ge\frac3{4(3\beta+1)}
\int dU\,v^3 .
}
\tag{19}
\]

There is no independent-link assumption.

## 5. A lower bound on the complete spatial partition

Use the subset where every one of the \(3N^3\) original links has
angle at most \(1/(16\sqrt{3\beta})\) from the identity.
The exact normalized \(SU(2)\) radial Haar law is
\((2/\pi)\sin^2\theta\,d\theta\). On this interval,
\(\sin\theta\ge\theta/2\) and \(\pi<4\), so each ball has Haar
measure at least
\[
\frac1{24}\left(\frac1{16\sqrt{3\beta}}\right)^3
=\frac1{98304(3\beta)^{3/2}}.
\]
The operator distance of a product of four unitary links from the
identity is at most the sum of their four distances. For each
original plaquette,
\[
1-\tfrac12\operatorname{tr}_{\mathbf2}U_p
=\tfrac12\|U_p-I\|_{\rm op}^2
\le 8\left(\frac1{16\sqrt{3\beta}}\right)^2.
\]
There are exactly \(3N^3\) plaquettes. Therefore on this subset
the exponent of \(v^3\) is at most \(3N^3/32\), giving

\[
\boxed{
\int dU\,v^3
\ge
e^{-3N^3/32}
\left[98304(3\beta)^{3/2}\right]^{-3N^3}.
}
\tag{20}
\]

The integral on the left is the complete positive integral over all
original fields. A positive subset provides a lower estimate of it;
the physical integration domain is unchanged.

Combining (16), (19) and (20) gives

\[
\boxed{\begin{aligned}
&\int dU\,v^3
\sum_a\left\|
F_m^{\rm can}\!\left[
\sum_{x,i,j}\gamma_0\gamma_i(D_i^jf)\lambda^j(x)
\right]_a\Omega
\right\|^2\\
&\quad\ge
\frac{
3e^{-(36+3/32)N^3}(2591/2592)^{12N^3}}
{16(m+7)(3\beta+1)
\left[98304(3\beta)^{3/2}\right]^{3N^3}}.
\end{aligned}}
\tag{21}
\]

## 6. All four physical test families and their full coefficient budgets

Set, as proposed by the coordinating author,
\[
q_a(U)=F_m^{\rm can}\!\left[
\sum_{x,i,j}\gamma_0\gamma_i(D_i^jf)\lambda^j(x)
\right]_a\Omega.
\tag{22}
\]
The original vacuum is gauge invariant, and the canonical density
is gauge equivariant. The derivative \(D_i^jf\) transforms as the
adjoint color at the marked site, so its contraction with
\(\lambda^j(x)\) is gauge invariant. Thus every \(q_a\) is a
physical Fock-valued gauge function. Scalar multiplication by \(v\)
or \(f\), and all central powers of \(K\), preserve this property.

The concurrent complete polynomial theorem [7, section 8] proves
for the entire canonical density a per-link highest weight at most
24 and coefficient sum at most \(e^{150N^3}\). Each original
linear fermion source has the same bound, in its correct left or
right ordering. Its full four-row column costs at most
\(2e^{150N^3}\). No inverse density is used in these polynomial
tests.

The exact plaquette trace expands into sixteen four-link matrix
coefficient products, each with scalar coefficient of modulus \(1/2\).
Thus its full coefficient sum is at most 8. Every generator
\(-i\sigma_j/2\) has one nonzero entry of modulus \(1/2\) in each row.
Differentiating one plaquette link therefore gives coefficient sum
at most 4 and retains per-link highest weight one. There are eight
original derivative slots and three colors. The full spinor matrices
\(\gamma_0\gamma_i\) have norm one. Hence the following complete
budgets apply:

\[
\begin{array}{c|c|c}
\text{test coefficient}&
\text{per-link highest weight}&
\text{full coefficient sum}\\ \hline
\Omega&0&1\\
f\Omega&1&8\\
(q_a)_a&25&192e^{150N^3}\\
(fq_a)_a&26&1536e^{150N^3}
\end{array}
\tag{23}
\]

The sums in (23) use the norm in the complete four-row direct sum
when \(a\) is present. The finite expansion keeps every matrix
coefficient; its complete unitary tensor decomposition does not
increase this norm budget, by Cauchy–Schwarz on the complete
orthogonal decomposition, including multiplicities [7].

Apply [7, equation (19)] with density power one and
\(\epsilon=1/4096<1/1920\), retaining the common degree 26 for
all four lines. It follows that the norm of each complete test
\(K^{-1/4096}(v\Omega)\),
\(K^{-1/4096}(fv\Omega)\),
\((K^{-1/4096}(vq_a))_a\),
\((K^{-1/4096}(fvq_a))_a\)
is at most its respective coefficient sum in (23) multiplied by

\[
\lambda_0(\beta)^{-3N^3/4096}
\left(\frac{I_1(\beta)}{I_{27}(\beta)}\right)^{360N^3/4096}
\left[(1+\beta)^6+63772920\right]^{3N^3}.
\tag{24}
\]

The factor of \(\lambda_0\) converts the normalized convolution in
[7] back to the unchanged \(K\). Every test is in the indicated
closed inverse-power domain. Smoothness and the complete polynomial
expansion give membership in the domain of \(J\) after restoring
the corresponding positive power of \(K\).

## 7. Matrix-element pairing and the exact lower bound

The complete operator \(K^{1/4096}J_aK^{1/4096}\) has a smooth
kernel and is Hilbert–Schmidt at every admitted finite cutoff.
This can be checked directly from the factorial decay of every
one-link Bessel coefficient: any positive fixed power still
dominates every fixed derivative and every finite representation
multiplicity. Equation (2) supplies only one derivative and bounded
matrix multiplications. Restricting to the original physical
Hilbert space preserves this norm property.

Pair the first test in (24) with the fourth, and the second with
the third. Cancellation of the closed inverse and positive powers
gives the exact identity, with the original inner product
conjugate-linear in its first entry:

\[
\begin{aligned}
&\sum_a
\left\langle K^{-1/4096}(vq_a),
K^{1/4096}J_aK^{1/4096}
K^{-1/4096}(fv\Omega)\right\rangle\\
&\quad-
\sum_a
\left\langle K^{-1/4096}(fvq_a),
K^{1/4096}J_aK^{1/4096}
K^{-1/4096}(v\Omega)\right\rangle\\
&=\int dU\,v^2\sum_a q_a^\dagger[J_a,f]\Omega\\
&=\frac2\beta\int dU\,v^3\sum_a\|q_a\|^2 .
\end{aligned}
\tag{25}
\]

In particular the entire magnetic term, every density derivative
and every connection term of \(J\) remain in the left side.
Their exact commutator cancellation, followed by the positive
four-row sum, is the reason the right side has a sign.

Hilbert–Schmidt Cauchy–Schwarz on the complete physical space bounds
the modulus of the left side by the desired four-row norm times
the sum of the two paired test-norm products. By (23) their total
coefficient factor is exactly
\[
8\cdot192e^{150N^3}+1536e^{150N^3}
=3072e^{150N^3}.
\]
Substitution of (21) and the square of (24) yields

\[
\boxed{\begin{aligned}
&\left\|K^{1/4096}J K^{1/4096}\right\|_{2,4}\\
&\quad\ge
\frac{
\lambda_0(\beta)^{3N^3/2048}
\left(I_{27}(\beta)/I_1(\beta)\right)^{45N^3/256}
(2591/2592)^{12N^3}
e^{-5955N^3/32}
}{
8192\,\beta(m+7)(3\beta+1)
\left[98304(3\beta)^{3/2}\right]^{3N^3}
\left[(1+\beta)^6+63772920\right]^{6N^3}
}.
\end{aligned}}
\tag{26}
\]

No common field amplitude or source normalization has been removed.

## 8. Exact elementary reduction to the coefficient 512

The original one-link eigenvalue is
\(\lambda_0(\beta)=\int dU\,e^{-\beta(1-\operatorname{tr}_{\mathbf2}U/2)}\).
On the complete angular ball
\(\theta\le(1+\beta)^{-1/2}\), the weight is at least
\(e^{-1/2}>1/2\), while
\(\sin\theta\ge\theta/2\) and \(\pi<4\).
Therefore

\[
\boxed{
\lambda_0(\beta)\ge
\frac1{48(1+\beta)^{3/2}}.
}
\tag{27}
\]

The complete adjacent-ratio estimate in [7, equation (20)] also gives

\[
-\log\frac{I_{27}(\beta)}{I_1(\beta)}
\le\frac{26(26+3)}{2\beta}
=\frac{377}{\beta}.
\tag{28}
\]

For complete transparency, the following upper bounds account for
each negative logarithm on the right side of (26), after division
by \(N^3\):

\[
\begin{array}{c|c}
\text{term}&\text{upper bound}\\ \hline
5955/32&187\\
12\log(2592/2591)&1\\
(3/2048)(-\log\lambda_0)&1+\log(1+\beta)\\
(45/256)(-\log(I_{27}/I_1))&17\\
3\log98304&36\\
(9/2)\log(3\beta)&9+5\log(1+\beta)\\
6\log[(1+\beta)^6+63772920]&108+36\log(1+\beta)\\
N^{-3}\log[8192\beta(m+7)(3\beta+1)]
&13+2\log(1+\beta)
\end{array}
\tag{29}
\]

These use \(m+7<8\), \(\beta\ge4\), \(N^3\ge1\), and
\[
\log48<4,\qquad \log98304<12,\qquad
\log63772921<18,\qquad \log196608<13.
\]
For exact certificates of these integer comparisons,
the finite rational Taylor sums give \(e^3>20\) and \(e^4>48\).
Thus \(e^{18}>20^6=64000000>63772921\),
\(e^{12}>48^3=110592>98304\), and
\(e^{13}>2\cdot48^3=221184>196608\).
Also \(e^{1/2}<2\) follows by bounding its full positive series
by the geometric series with ratio \(1/2\).

The constants and logarithmic coefficients in (29) sum exactly to
\[
187+1+1+17+36+9+108+13=372,\qquad
1+5+36+2=44 .
\]
Hence the negative logarithm of (26) is at most
\[
N^3[372+44\log(1+\beta)]
\le512N^3[1+\log(1+\beta)],
\]
which proves (1).

## 9. Scope and provenance

This supplies the previously missing quantitative physical
commutator anchor for the complete middle current. Propagation
through further kinetic powers, the exterior density multiplications
and long physical thermal words requires the separate complete
operator estimates. No such propagation is inferred from a scalar
partition alone. A physical Ward numerator sign and the unchanged
mass-search conclusion remain separate requirements.

The primary exact verifier checks the full original Clifford and
coherent block identities, the exact unit-plaquette derivative
identity and finite-period slot multiplicities, the complete
one-variable integral identities, and every explicit rational
constant above. It does not execute the full \(N=36\) interacting
integral. The earlier reviewed complete-reference packet is unchanged.

[1] Pinned `relative/sources/source_transfer_theorem.md`,
sections 1–3, in `b08_actual_admissibility_20261128`.

[2] Pinned `relative/sources/thermal_response.md`,
section 1, in the same packet.

[3] Pinned `b08_physical_sign_search_20261128/acceptance/complete_temporal_clover_commutator.md`,
equations (3)–(7).

[4] Pinned `relative/sources/physical_current_discrete_wronskian.md`,
equation (8), in `b08_actual_admissibility_20261128`.

[5] Pinned `b08_signal/determinant/sources/all_slab_majorana_transfer.md`,
section 2, the original temporal-diagonal coherent frame and exact
Majorana-to-coherent change of variables.

[6] Pinned `relative/sources/physical_wilson_kinetic_characters.md`,
in `b08_actual_admissibility_20261128`.

[7] Concurrent
`target4050-admissibility/fractional_inverse_spatial_density.md`,
sections 7–8, by `/root/actual_admissibility_4050`.
