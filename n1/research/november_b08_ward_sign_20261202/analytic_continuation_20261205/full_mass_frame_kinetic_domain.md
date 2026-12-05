# The complete inverse-square-root mass frame has a uniform one-link kinetic domain

5 December 2026 (Asia/Shanghai). Human operator: Li Botao.
Author: ChatGPT GPT-6 Astra Pro, `/root/majorana`.
Issue #150, task `cliff40-16`, Wilson–Majorana B08.3.3 supplier;
existing PR #292. Instruction main:
`35deed1870084fb8284d09dd254b9b13c4f57685`.
Physical-source input: `d43738025b4c6b7a4e8691e8e89e557bfacc2a07`.

The root proposed the complete operator-valued Fourier series, the
six-derivative resolvent estimate and the general-spin multiplier bound.
The author verified the actual link derivative, derived the rational
summation constants and the complete frame/clover smoothing theorem.
The earlier complete-clover uncertainty and one-link smoothing proofs
remain separately attributed inputs.

This result removes the nonpolynomial `B_m^{-1/2}` one-link form-domain
obstacle named in `full_clover_kinetic_smoothing.md`, Section 4.
It keeps the entire original spatial one-particle matrix and every
Fourier representation. It supplies no identification of a changed
polar frame with the physical magnetic mark and no estimate through
the two complete thermal arcs.

## 1. Original matrix and one-link derivatives

Use the original full one-slice matrix

\[
B_m=(1+m)I+W_s,
\qquad 0\preceq W_s\preceq6I,
\qquad m>-1.
\tag{1}
\]

The matrix acts on all original `6N^3` coherent one-particle
coordinates. There is no restriction of that space. Tensor factors
for the full Fock space, physical source labels and Hilbert–Schmidt
spectators may be included throughout. The chosen spatial link occurs
in one forward hopping block and its adjoint block; `N>=36` keeps
their two sites distinct. Their coefficient is exactly `-1/2` in
the literal definition

\[
B_m=(m+4)I-\frac12\sum_{i=1}^3(T_i+T_i^\dagger).
\tag{2}
\]

Each original adjoint Haar generator has operator norm one on the
three adjoint colors. Any ordered derivative of its one-link adjoint
matrix is a product of these generators and that unitary adjoint
matrix. Its norm is at most one. The two off-diagonal hopping blocks
of the differentiated Hermitian matrix therefore have total operator
norm at most one half. In particular the following slightly weaker
bound holds for every ordered nonempty list of Haar derivatives:

\[
\left\|L_e^{a_r}\cdots L_e^{a_1} B_m\right\|\le1.
\tag{3}
\]

The adjoint block remains the adjoint after the full ordered list:
real Haar differentiation commutes with matrix adjunction. No
commutation of distinct Haar derivatives is used.

The full inverse square root has the norm-convergent resolvent integral

\[
B_m^{-1/2}
=\frac1\pi\int_0^\infty
u^{-1/2}(B_m+uI)^{-1}\,du.
\tag{4}
\]

In an ordered derivative of length `r`, the inverse derivative formula
places `k` nonempty derivative blocks between `k+1` full resolvents.
There are `k!` times the number of partitions of an `r`-element set
into `k` nonempty subsets such ordered placements. Within each block
the original derivative order is retained. Equations (1), (3), and
(4) then give the full operator bound obtained by summing these
placements, with coefficient

\[
\frac1\pi\int_0^\infty
u^{-1/2}(1+m+u)^{-k-1}\,du
=\frac{\binom{2k}{k}}{4^k}(1+m)^{-k-1/2}.
\tag{5}
\]

For six ordered derivatives the result is explicitly

\[
\begin{aligned}
\left\|L_e^{a_6}\cdots L_e^{a_1} B_m^{-1/2}\right\|
\le{}&\frac12(1+m)^{-3/2}
 +\frac{93}{4}(1+m)^{-5/2}
 +\frac{675}{4}(1+m)^{-7/2}\\
&+\frac{6825}{16}(1+m)^{-9/2}
 +\frac{14175}{32}(1+m)^{-11/2}
 +\frac{10395}{64}(1+m)^{-13/2}.
\end{aligned}
\tag{6}
\]

The positive one-link Haar Laplacian is the existing quadratic
Casimir `-sum_a (L_e^a)^2`. Its third power has exactly 27 ordered
six-derivative terms. At the actual negative endpoint, equations
(1) and (6) therefore give

\[
\boxed{
\begin{aligned}
\|B_{-1/2}^{-1/2}\|&\le\sqrt2,\\
\left\|L_e^{a_6}\cdots L_e^{a_1}B_{-1/2}^{-1/2}\right\|
&\le32839\sqrt2,\\
\left\|\left[-\sum_{a=1}^3(L_e^a)^2\right]^3
B_{-1/2}^{-1/2}\right\|
&\le886653\sqrt2.
\end{aligned}}
\tag{7}
\]

Every constant is independent of the original spatial volume. In
particular no number of one-particle matrix entries multiplies (7).

## 2. Complete general-spin multiplier inequality

Use the original Wilson convolution `K_e` and its eigenvalues
`lambda_j=2 exp(-beta) I_(2j+1)(beta)/beta`, with `beta>=1`.
The Bessel bounds in `full_clover_kinetic_smoothing.md`, equations
(1)–(2), imply, for every `j>=1/2`,

\[
-\log\frac{\lambda_j}{\lambda_0}
\ge\frac j2\operatorname{arsinh}(2j/\beta).
\tag{8}
\]

Indeed at least `j` terms in the complete sum have index at least
`j`; concavity gives `arsinh(j/beta)>=arsinh(2j/beta)/2`.
Here `s=0,1/2,1,...` is the spin of a matrix coefficient multiplying
the full gauge column. It is not the translation argument of the
companion uncertainty proof. The same Bessel upper bound gives

\[
\begin{aligned}
-\log\frac{\lambda_{j+s}}{\lambda_0}
&\le(2j+2s)\operatorname{arsinh}((2j+2s+1)/\beta)\\
&\le4(2s+1)(2s+2)
       \left[-\log\frac{\lambda_j}{\lambda_0}\right]
       \qquad(j\ge1/2),\\
-\log\frac{\lambda_s}{\lambda_0}
&\le\frac{s(2s+3)}\beta.
\end{aligned}
\tag{9}
\]

For the second line, bound `2j+2s` by `(2s+1)2j` and
`2j+2s+1` by `(2s+2)2j`, then apply concavity and (8).
The last line is the exact sum of `(nu+1)/beta` for
`nu=1,...,2s`; it treats the old trivial representation.

Let the full unitary spin-`s` matrix act by multiplication on its
ordinary matrix columns. The exact right-Haar product rule adds its
spin generators to the old generators. The complete tensor product
contains all spins between `|j-s|` and `j+s`; none has a larger
convolution logarithm than the latter. Equations (8)–(9), applied
to every joint Casimir eigenspace, prove the quadratic-form inequality

\[
\begin{aligned}
&D^s(U_e)^\dagger[-\log(K_e/\lambda_0)]D^s(U_e)\\
&\qquad\preceq
4(2s+1)(2s+2)[-\log(K_e/\lambda_0)]
 +\frac{s(2s+3)}\beta I.
\end{aligned}
\tag{10}
\]

`D^s(U_e)` denotes the complete usual spin-`s` representation
matrix. Its individual scalar entries consequently obey the same
upper form bound on any full column. The analogous left-Haar
argument covers inverse matrices. This is the full spectrum
argument; no bounded set of representations replaces the gauge
Hilbert space.

## 3. The entire operator-valued Fourier series and its rational sums

Keep every other original gauge link fixed only for this Fourier
calculation. Each Fourier coefficient of `B_m^{-1/2}` is an
operator on the entire original one-particle space. It is the
normalized Haar integral of that full matrix against the conjugate
of one spin-`s` matrix entry. Three integrations by parts with the
positive Haar Laplacian give, for `s>0`,

\[
\left\|\int dU_e\,
B_m^{-1/2}\,\overline{D^s_{ab}(U_e)}\right\|
\le
\frac{
\left\|[-\sum_c(L_e^c)^2]^3B_m^{-1/2}\right\|_{\infty}
}{[s(s+1)]^3}.
\tag{11}
\]

The supremum is over the original link, and the right side of (7)
is uniform in all remaining links. The Fourier inversion coefficient
is `2s+1`, and there are `(2s+1)^2` matrix entries. Thus the complete
operator norm and form norm series can be bounded without a factor
depending on the one-particle dimension.

The two needed full positive sums satisfy the explicit rational bounds

\[
\boxed{
\begin{aligned}
\sum_{s=1/2,1,\ldots}
\frac{(2s+1)^3\,2\sqrt{(2s+1)(2s+2)}}{[s(s+1)]^3}
&\le192,\\
\sum_{s=1/2,1,\ldots}
\frac{(2s+1)^3\sqrt{s(2s+3)}}{[s(s+1)]^3}
&\le72.
\end{aligned}}
\tag{12}
\]

For a direct check put `ell=2s`, a positive integer indexing this
complete sum. The square-root numerators are at most `2 ell+3`
and `3(2 ell+3)/8`, respectively. The first summand is therefore at
most `192/[ell(ell+1)]`. Its required exact polynomial inequality is

\[
\begin{aligned}
&3\ell^2(\ell+2)^3-(\ell+1)^4(2\ell+3)\\
&\quad=(\ell-1)^5+12(\ell-1)^4+50(\ell-1)^3
 +86(\ell-1)^2+51(\ell-1)+1>0.
\end{aligned}
\tag{13}
\]

The second summand is at most three eighths of the first upper
summand. The complete telescoping sum of `1/[ell(ell+1)]` equals
one, proving (12). In particular the full Fourier series converges
in operator norm and its action on every logarithmic-form-domain
column converges in form norm. These convergent sums retain every
Fourier coefficient; they do not change the regulator.

## 4. Actual full inverse-square-root frame bound

The trivial Fourier coefficient has operator norm at most
`(1+m)^(-1/2)`. Apply (10) to each complete nontrivial coefficient
in (11), then use the triangle inequality and (12). At `m=-1/2`,
equation (7) yields the explicit result

\[
\boxed{
\begin{aligned}
&\left\|[-\log(K_e/\lambda_0)]^{1/2}
B_{-1/2}^{-1/2}\psi\right\|\\
&\quad\le
170237377\sqrt2\,
\left\|[-\log(K_e/\lambda_0)]^{1/2}\psi\right\|
 +63839016\sqrt{\frac2\beta}\,\|\psi\|.
\end{aligned}}
\tag{14}
\]

The exact integer calculations are

\[
1+192\cdot886653=170237377,
\qquad72\cdot886653=63839016.
\tag{15}
\]

Equation (14) holds for every full source column in the original
one-link logarithmic form domain. The complete `B_{-1/2}^{-1/2}`
matrix acts on its original one-particle index; all other source and
Fock coordinates are spectators and remain present. It is not an
estimate for the different nonlinear second-quantized operator
`Gamma(B_{-1/2}^{-1/2})`.

## 5. Complete local clover, mass frame, and one original convolution

Normalize the complete column `psi` to norm one, and use the original
link and literal local three-color clover of the two companion notes.
Each `F_ij^a` in this statement is its actual scalar gauge coefficient
acting on the full column; it commutes with the full matrix multiplier
`B_{-1/2}^{-1/2}`. This specifies both orders without identifying a
spatially summed magnetic source with one such coefficient.

Apply (14) to every full daughter `F_ij^a psi` and sum all three
colors. The earlier complete-clover energy estimate and its full
coefficient bound `sum_a |F_ij^a|^2<=4` give

\[
\begin{aligned}
&\left\{\sum_a
\left\|[-\log(K_e/\lambda_0)]^{1/2}
B_{-1/2}^{-1/2}F_{ij}^a\psi\right\|^2\right\}^{1/2}\\
&\quad\le170237377\sqrt2
 \left[\frac{25}{4}\langle-\log(K_e/\lambda_0)\rangle
       +\frac5{4\beta}\right]^{1/2}
 +127678032\sqrt{\frac2\beta}.
\end{aligned}
\tag{16}
\]

In particular its square is at most

\[
25\cdot170237377^2\,
\langle-\log(K_e/\lambda_0)\rangle
+\frac{5\cdot170237377^2+16\cdot63839016^2}{\beta}.
\tag{17}
\]

All quantities in (16)–(17) are calculated in this same original
kinetic coordinate space. The exact pointwise upper spectral bound
`B_{-1/2}<=13 I/2` and the companion uncertainty theorem also give

\[
\sum_a\|B_{-1/2}^{-1/2}F_{ij}^a\psi\|^2
\ge
\frac{2}{
13\{14400\langle-\log(K_e/\lambda_0)\rangle
[\beta+72\langle-\log(K_e/\lambda_0)\rangle]+288\}}.
\tag{18}
\]

Spectral Jensen on the full three-color daughter family now proves

\[
\begin{aligned}
&\sum_a\left\|(K_e/\lambda_0)^{1/2}
B_{-1/2}^{-1/2}F_{ij}^a\psi\right\|^2\\
&\ge
\frac{2}{
13\{14400\langle-\log(K_e/\lambda_0)\rangle
[\beta+72\langle-\log(K_e/\lambda_0)\rangle]+288\}}\\
&\quad\times\exp\Bigg\{-\frac{13}{2}
\{14400\langle-\log(K_e/\lambda_0)\rangle
[\beta+72\langle-\log(K_e/\lambda_0)\rangle]+288\}\\
&\hspace{36mm}\times\left[
25\cdot170237377^2\langle-\log(K_e/\lambda_0)\rangle
+\frac{5\cdot170237377^2+16\cdot63839016^2}{\beta}
\right]\Bigg\}.
\end{aligned}
\tag{19}
\]

Its right side is strictly positive at every finite original moment.
For the complete source-plane columns, substitute their corrected
original kinetic-cut moment bound from the companion proof, equation
(15). The right side decreases with that moment. This is therefore
an actual bound at `m=-1/2`, `beta=4 log N`, all required periods,
including the finite prefix. To replace `K_e/lambda_0` by `K_e`,
multiply the entire right side by the original `lambda_0`.

If the source-plane column has no open one-particle coefficient index,
the stated application tensors it with a fixed unit vector in the
original one-particle source-coefficient space. That operation leaves
the one-link moment unchanged. The result controls that full coefficient
leg; it does not identify it with the contracted canonical CAR row.

## 6. Remaining physical scope

The nonpolynomial inverse-square-root frame is now bounded in the
one-link logarithmic domain by (14), with a complete smoothed local
clover consequence (19). No assumption that this frame has bounded
polynomial degree remains in those statements.

The spatially summed canonical magnetic CAR row, its exact polar
transport, the electric row and density derivatives, and both full
thermal arcs still require their own joint original-normalized
comparison. Multiplication by further convolutions changes the
intermediate moments; (19) does not silently iterate them.
The actual negative Ward numerator and the original critical-mass
witnesses remain open. No original gate, score or physical field
content is changed.

## 7. Verification

`check_full_mass_frame_kinetic_domain.py` checks the six-derivative
partition coefficients, the exact endpoint constants, the rational
complete-series summation, the actual single-link adjoint derivative
norm, complete tensor-Casimir spectra, and every displayed algebraic
frame/clover coefficient. These finite checks support only their
executed identities. The analytic operator-valued Fourier argument
above covers the complete spectrum and every original matrix size;
no gauge integral or Ward sign computation is claimed.

During the root's independent audit, the preliminary second sum in
(12) was rejected: `s(2s+3)=ell(ell+3)/2`, whereas its first draft
used the denominator four. The published calculation uses the corrected
sum `72` and coefficient `63839016`, including (16)–(19). The checker
retains an exact negative control that rejects the erroneous first
summand bound. No acceptance or score was assigned to that draft.
