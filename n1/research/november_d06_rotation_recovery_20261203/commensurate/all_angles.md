# A finite-cutoff all-angle bound from the single ternary generator

Let \(T\) be the original **normalized signed** physical source distribution on a fixed finite roster, with all spin components present, and let \(\rho\) be the target spin action on the corresponding smooth tests. Neither \(T\) nor its signed measure needs to be positive. Use a compact orbit of separated test supports in a common lifted spin chart, allowing the local stencil halos. All six infinitesimal rotations preserve this guarded family. The proper spatial half-turns \(H,J\) of the [single-generator calculation](bridge.md) act equivariantly in the chosen calibration. The argument also works if their defects each obey the same bound as \(g\).

Suppose the single physical rotation \(g=((1+i+j)/\sqrt3,(1+i-j)/\sqrt3)\) satisfies
\[
 |T(\rho(g)K)-T(K)|\le\epsilon\|K\|_{C^r}                         \tag{4}
\]
for every smooth component test \(K\) in this family, including the differentiated tests below. One can use an invariant choice of tensor norms or equivalent norms on the fixed compact orbit. This is a norm bound on the whole test space in the guard. An estimate for one chosen polarization or just the original \(F\) does not imply it. The bound can come from the two signed endpoints and interpolation term of equation (3) in the [cross-cutoff comparison](bridge.md).

Then the **same error rate** controls every angle, with one more derivative on the physical test:
\[
 \sup_{b\in\mathrm{Spin}(4)} |T(\rho(b)F)-T(F)|
       \le C_{E,r,\rho}\epsilon\|F\|_{C^{r+1}}.                    \tag{5}
\]
The constant uses only the fixed subgroup, roster representation, compact and seminorms. It is independent of cutoff, volume, coupling and sign of the measure on a common guard. Its numerical value is not computed. This finite result uses no angular Ward identity and no assumption that \(T\) already converges.

**Proof.** Write \(\Gamma=\mathrm{SU}(2)\times\mathrm{SU}(2)\) and \(D_F(b)=T(\rho(b)F)\). For a fixed finite regulator, moving a smooth continuum test through a fixed finite signed distribution, including prescribed finite differentiated contacts, makes \(D_F\) smooth on \(\Gamma\). More generally continuity of \(T\) as a distribution suffices. The spin action on every tensor label is part of \(\rho\). An operation that rounds moving insertion positions to nearest sites would need a different regularity argument.

Set \(c=(-1+2i+2j)/3\), \(d=(-1+2i-2j)/3\). The symmetric set \(S=\{c,c^{-1},d,d^{-1}\}\) generates a dense subgroup of \(\mathrm{SU}(2)\) by the two axis circles. Its usual complex \(2\times2\) unitary matrices have algebraic entries. The Bourgain–Gamburd spectral gap gives a strictly positive upper gap for the normalized symmetric averaging operator \(A_S\) on the complement of the constants. Taking \(P_0=(I+A_S)/2\) makes this a nonnegative self-adjoint contraction, with \(L^2_0\) norm strictly below one. Apply the theorem to each simple factor, with the same fixed generators. [Bourgain and Gamburd, Theorem 1 and the paragraph on density](https://arxiv.org/pdf/1108.6264#page=2), [published paper](https://doi.org/10.4171/JEMS/337)

On \(\Gamma\), use the Markov operator \(P=(P_0\otimes I+I\otimes P_0)/2\) and normalized Haar projection \(\Pi\). Decomposing the two tensor factors into constants and mean-zero functions gives \(\|P^m-\Pi\|_{2\to2}\le\lambda^m\) for some fixed \(\lambda<1\). Positivity and preservation of constants give \(\|P^m-\Pi\|_{\infty\to\infty}\le2\). Interpolating the two bounds and telescoping powers yields
\[
 \|Y-\Pi Y\|_8\le B\|(I-P)Y\|_8,\qquad B=2^{3/4}/(1-\lambda^{1/4}).
\]
Indeed \(\|P^m-\Pi\|_{8\to8}\le2^{3/4}\lambda^{m/4}\); sum \(P^m(I-P)Y\), whose argument has mean zero. Each pure generator in the support of \(P\) is a word in \(g,g^{-1},H,J\) and their inverses with at most two occurrences of \(g^{\pm1}\). Left multiplication on the orbit therefore changes \(D_F\) by at most \(2C\epsilon\|F\|_{C^r}\). For an inverse step apply (4) to the inverse-transformed test. The intermediate tests all stay in the guard. If \(H,J\) have bounded residuals instead of exact invariance, sum their contributions along these fixed words.

For each of a fixed basis of six Lie algebra vectors \(X\), differentiate along \(b\exp(tX)\). This left-invariant vector field commutes with the left translations used in \(P\), and
\[
 X D_F(b)=T\big(\rho(b)\,\mathrm d\rho(X) F\big).
\]
The test \(\mathrm d\rho(X)F\) has one orbital derivative per summand in the infinitesimal action, plus a zeroth-order spin generator on each slot. Its \(C^r\) norm is at most \(C_{E,r,\rho}\|F\|_{C^{r+1}}\). Thus \((I-P)D_F\) and each \((I-P)X D_F\) obey the corresponding generator bound in \(L^\infty\), hence in \(L^8\). Haar invariance gives \(\Pi X D_F=0\). The preceding \(L^8\) inequality bounds \(\|D_F-\Pi D_F\|_{W^{1,8}}\) by \(C\epsilon\|F\|_{C^{r+1}}\). Morrey's inequality on the compact six-dimensional group bounds its supremum norm, and comparison with \(D_F(1)\) costs a factor two. This proves (5).

The group has a mathematical spectral gap in this proof. The statement asserts no physical mass gap. Its outstanding physical input is (4) for the original signed, calibrated Wilson–Majorana source roster. Separated tests retain the zero interslot contact region along their orbit. A statement for all contact distributions requires (4) with those prescribed diagonal distributions included. The argument also keeps boundary terms raised by (4) on the same orbit. Two independent OpenAI Codex proof checks verified the interpolation, left translations, Haar means, differentiability and compact-support conditions.
