# Independent AI review of exact fine Pfaffian elimination

29 November 2026. Reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/signed_orientation_38`. Human operator: Li Botao.
Reviewed work: `../exact/exact_fine_pfaffian_elimination.md`, by the
separately tasked agent `/root/exact_fine_38`, from PR #225
`478dbb65198ba7f5591d2a1bdc145ffc59a0edd2`.

**Decision: the finite exact-factorization theorem is supported by the
displayed argument, with the source-edge counting correction below.
It establishes no integrated center, physical determinant margin, tuned
mass, or score increment.** This is an internal AI analytic review,
not external human refereeing or formal proof verification.

## 1. Accretivity, complete charge pairs, and the uniform pivot bounds

The proof imports the original one-slice identity
\(D_{ff}=(4+m)I-H\), \(\|H\|\le3\). It therefore has the genuine
complex-Hilbert-space bound

\[
\operatorname{Re}\langle y,D_{ff}y\rangle
\ge(1+m)\|y\|^2,
\qquad 1+m\ge2591/2592>0.
\]

For a set of eliminated complete charge pairs, substitute the full vector
\((-D_{ee}^{-1}D_{er}x,x)^T\) into this inequality. The first block of
its image under \(D_{ff}\) vanishes. Its quadratic form is consequently
exactly the Schur quadratic form, not a bound obtained by discarding
cross terms. This proves equation (6), including the positive term
\((1+m)\|D_{ee}^{-1}D_{er}x\|^2\), without a normality hypothesis.
Every principal eliminated matrix is invertible by the same strict
accretivity.

The complete reordering in equation (4) indeed sends the original charge
matrix to \(\epsilon\oplus\epsilon\); its determinant is \(-1\) on
each complete four-spinor block. Applying the same reordering to the
Majorana variables and all source rows multiplies both Pfaffians by the
same sign. This preserves the original normalized source integral.

For a complete-pair partition the charge matrix is block diagonal.
The Majorana Schur complement is therefore precisely the remaining
charge matrix times the Wilson Schur complement. The relation
\(D^T C=CD\) survives. Directly,

\[
\begin{pmatrix}a&c\\b&d\end{pmatrix}\epsilon
-\epsilon\begin{pmatrix}a&b\\c&d\end{pmatrix}
=\begin{pmatrix}-2c&a-d\\a-d&2b\end{pmatrix}.
\]

Thus a diagonal block on one complete charge pair is scalar, and its
real part is at least \(1+m\). This is the required nonzero-pivot
statement. A scalar coordinate diagonal of the original skew matrix
would be zero; the proof correctly uses full charge pairs instead.

The upper bound also survives arbitrarily many steps. The exact inverse
identity is

\[
\operatorname{Re}D_{ff}^{-1}
=D_{ff}^{-\dagger}(\operatorname{Re}D_{ff})D_{ff}^{-1}
\succeq\frac{1+m}{\|D_{ff}\|^2}I.
\]

The inverse of any Schur complement is the corresponding principal
block of this inverse. Its Hermitian part has the same lower bound;
Cauchy--Schwarz gives the same lower bound for its smallest singular
value. Inverting gives a Schur norm at most
\(\|D_{ff}\|^2/(1+m)\), and therefore the same upper bound for each
scalar pair pivot. The endpoint arithmetic is correct:

\[
\frac{(18145/2592)^2}{2591/2592}
=\frac{329241025}{6715872}<50.
\]

This is a bound on a fine elimination pivot, and the proof explicitly
does not identify it with the original response determinant.

## 2. Fraction-free identity and source continuation

The signs in the pair recursion are correct because
\((p\epsilon)^{-1}=-\epsilon/p\). With the author's current Schur
matrix and previous principal Pfaffian, substituting
\(M=qA_{\mathrm{current}}\) gives

\[
M_{ij}^{\mathrm{next}}
=\frac{pM_{ij}-M_{0i}M_{1j}+M_{0j}M_{1i}}q.
\]

Each scaled entry is the principal eliminated Pfaffian bordered by its
two remaining indices. The numerator is consequently divisible by the
previous principal Pfaffian as a polynomial identity. This justifies
the polynomial continuation at a symbolic zero of that Pfaffian; the
physical fine-domain calculation encounters none of those zeros. The
unscaled Schur matrix remains a quotient. The proof states this
distinction explicitly and does not assert that the Schur matrix itself
is polynomial.

The ordered-source border in equation (17) has the right sign under
the original convention \(\int d_C\lambda\,e^{-\lambda^TA\lambda/2}
=\operatorname{Pf}A/\operatorname{Pf}C\). For example, in two variables
the ordered insertion has integral \(-1/\operatorname{Pf}C\), which
is exactly the Pfaffian of its four-by-four source border divided by
\(\operatorname{Pf}C\). In four variables, take a fine block
\((2+m)\epsilon\), a retained block \(m\epsilon\), and the two
ordered retained variables as source. The vacuum and source
coefficients are respectively

\[
(2+m)m,\qquad -(2+m).
\]

At \(m=0\) they equal \(0,-2\). Their retained source does not
vanish with the vacuum Pfaffian. Its derivative is \(-1\), also
finite. This checks exactly the kernel-stratum issue, without using
an inverse retained covariance. This is an auxiliary Grassmann
calculation, not an original Wilson volume.

I found one counting typo in the first draft: with \(2k\) external
source rows there are exactly \(2k\) source-to-physical matching
edges, not \(k\). The author corrected that sentence. The displayed
mass-degree bound \(6N^4-k\) was already correct: the remaining
\(12N^4-2k\) physical rows require \(6N^4-k\) internal matching
edges. No theorem or numerical bound changed.

## 3. Complete derivatives and work counts

The differentiated skew Schur update keeps both differentiated off-block
factors and the derivative of the inverse pair pivot, with the correct
minus sign. The mass derivative of the retained Wilson Schur matrix is

\[
I+D_{rf}D_{ff}^{-2}D_{fr}.
\]

The fine conditional mass insertion thus has the stated trace term and
retained quadratic term; the retained original mass insertion supplies
the identity term separately. A zero fine fermion part of a separated
source row does not make its clover coefficient independent of fine
links. The proof explicitly differentiates these source coefficients,
the fine Pfaffian, the retained exponential, and the original gauge
weight. Its final normalized response is the complete connected one.

The dense and plane-front counts follow by summing the numbers of
remaining upper-triangle entries updated after each charge pair.
Independent exact sums reproduce

\[
\sum_{j=0}^{k-1}\binom{2j}{2}
=\frac{k(k-1)(4k-5)}6,
\]

and each of the three front polynomials in equation (23). At the
original example period the numerical values are exactly

\[
14624516214239040,
\qquad 204984871836480.
\]

The maximum three-plane fine front is \(36N^2\). Plane zero retained
until the end connects the periodic wrap; at each step fill is confined
to the two later planes in the current front. This justifies the bound
for fine factorization. The counts exclude retained-interface assembly,
source evaluation, exact integer bit lengths, and gauge integration.
The proof discloses these exclusions and makes no total speedup claim.

## 4. Independent replay and accepted scope

The reviewer independently wrote and ran
`replay_exact_fine_independent.py`. It constructs a different complete
twelve-coordinate Wilson fine matrix from three noncommuting adjoint
rotations, keeps all four spinor positions and all three colors, verifies
that the matrix is nonnormal, and checks its accretivity, inverse
identity, one nontrivial complete-pair Schur complement, and scalar
pair blocks by exact rational arithmetic. It also checks a generic
six-by-six Pfaffian condensation identity and its polynomial value at
a zero intermediate symbolic pivot, the work-count polynomials, and
the retained-kernel source example above. The companion replay JSON
records the exact inspected proof SHA-256. These replay assertions
are not additional primary scientific groups.

This finite check resolves risks in the complex adjoint, inverse-block,
pair, and source-sign manipulations. The all-background and all-period
statements rely on the analytic argument reviewed in Sections 1--3.
No finite check is presented as a physical gauge integral.

The accepted bounded result is a globally regular exact fine
factorization, including polynomial source coefficients across retained
kernels. The remaining signed gauge integral, the physical determinant
margin at the same mass, and the original trajectory-valid tuning
condition remain unproved. The requested score increase is not supported
by this result alone.
