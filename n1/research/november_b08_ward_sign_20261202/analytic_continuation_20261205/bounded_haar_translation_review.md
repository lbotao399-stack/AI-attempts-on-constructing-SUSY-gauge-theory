# Independent review of the full Haar-translation theorem

5 December 2026, Asia/Shanghai. Human operator: Li Botao.
Reviewer: ChatGPT GPT-6 Astra Pro, /root/source_integrability.
Author of the reviewed theorem: /root/overlap_audit.
The root's disclosed contribution to the finite-shift commutator is
not a contribution by this reviewer.

I reviewed and independently replayed these frozen files:

| File | SHA-256 |
| --- | --- |
| bounded_haar_translation.md | 39ec69e6c879d067b5d9b1473b53032eb0cfe0cba442a5c89c23e149f5250040 |
| check_bounded_haar_translation.py | fe52b4b31f67d3385d4023c73ed5c5d14d3bb675cbd7e9a7910954684b6c95f6 |

I separately fetched the actual immutable physical inputs, rather than
inferring their placement from the new manuscript:

| Input | Commit | Git blob |
| --- | --- | --- |
| negative_mass_source_plane_coercivity.md | d43738025b4c6b7a4e8691e8e89e557bfacc2a07 | 4a1750cdb72fbda52e2b59ad15d4801509aceeae |
| reader_slope_20261202/native_reader_frame_correction.md | d43738025b4c6b7a4e8691e8e89e557bfacc2a07 | d1df40923feb50bac4c029e026af0e2fef08a5f0 |
| transport_leakage_20261202/original_color_fermion_contraction.md | d43738025b4c6b7a4e8691e8e89e557bfacc2a07 | c7583abcece761d8ac4a7362f31b2bc2f6291110 |
| stage30_20261124/wilson/ward/current_and_ward.md | 7e9f165bab5eae628409d158ba6c9ec9f38cc2ce | 05529a8a27a14f7d99d927dc5f1daac5a51e85f5 |

The first three paths are relative to the existing Wilson Ward-sign
research directory; the last is relative to the research directory.
They retain their stated scientific scope. The historical source-plane
file contains a spin-frame correction notice. I read the cited repair:
its paired complete-adjoint argument restores the original numerical
Gram floor and kinetic moment. The erroneous historical mixed
Clifford coefficient is not used in this review.

## 1. Haar normalization and the Bessel inequality

For the normalized SU(2) class integral the character is
\(\sin((2j+1)\theta)/\sin\theta\) and the Haar density is
\(2\sin^2\theta/\pi\). The scalar convolution eigenvalue is the
character integral divided by \(2j+1\). Integration by parts supplies
exactly the cancelling factor \((2j+1)/\beta\), yielding

\[
 \lambda_j=\frac{2e^{-\beta}}{\beta}I_{2j+1}(\beta).
\]

Thus the eigenvalue ratio in (1) has no omitted representation
dimension. Every nonnegative half-integer spin is included.

I independently opened the primary NIST formulas
[10.9.26](https://dlmf.nist.gov/10.9.E26),
[10.27.6](https://dlmf.nist.gov/10.27.E6), and
[10.29.1](https://dlmf.nist.gov/10.29.E1).
Applying the imaginary-argument connection to the two Neumann
products with orders \((\nu,\nu)\) and \((\nu-1,\nu+1)\) cancels the
same total phase. Their integrands differ by
\(1-\cos(2\theta)=2\sin^2\theta\). This gives exactly the positive
integral in (2), with coefficient \(4/\pi\), for every positive
integer \(\nu\) and every \(\beta>0\).

The orientation of the strict inequality matters. Dividing the
positive difference by \(I_\nu I_{\nu+1}\), then applying the
recurrence, gives

\[
 \frac{I_\nu}{I_{\nu+1}}>
 \frac{I_{\nu-1}}{I_\nu}
 =\frac{I_{\nu+1}}{I_\nu}+\frac{2\nu}{\beta}.
\]

Solving this scalar inequality gives the displayed upper bound
\(I_{\nu+1}/I_\nu<\exp[-\operatorname{arsinh}(\nu/\beta)]\).
It does not give the opposite inequality. The derivative test for
\(\operatorname{arsinh}x\ge x/(1+x)\) is valid for all \(x\ge0\).
Summing from one through \(2j\) proves the first two bounds in (3).
I checked both subtraction numerators in its final two cases:

\[
 j[4j(\beta-j)+3\beta],\qquad
 j[2(j-\beta)+3].
\]

Their signs are correct on their respective domains. The spin-zero
case has both sides zero.

## 2. The complete generator and operator form

With the original \(T_a=-i\sigma_a/2\), the spin-\(j\) anti-Hermitian
generator has norm \(j\), not \(2j\). Its finite translation error
therefore has squared norm at most
\(\min(4,j^2/\beta^2)\). Dividing this by the last bound in (3) gives
the respective upper ratios

\[
 \frac{3}{2\beta},\qquad
 \frac{3j}{2\beta^2},\qquad
 \frac6j
\]

on \(j\le\beta\), \(\beta\le j\le2\beta\), and \(j\ge2\beta\).
All are at most \(3/\beta\). This proves (4) on every spin.

The central convolution and each fixed left or right translation
preserve its full representation spaces and multiplicities.
Summing the nonnegative spectral inequalities proves (5) on the
quadratic-form domain of the logarithmic operator; with an infinite
right side it remains an extended-form inequality. The actual
current moment supplies that form-domain membership. Tensoring with
the other links and the complete original Fock space changes no
constant.

A unit generator transported by another link is also covered. Its
direction is fixed when the varied link is integrated, the resulting
map preserves that link's Haar measure, and its coefficient commutes
with the varied link's central convolution. It has the same spin-\(j\)
norm. No unbounded Casimir moment is inferred.

For the original outgoing and incoming generators on distinct bonds,
the finite translations commute. Expanding their product difference
into two terms and applying the squared triangle bound gives the
stated \(6/\beta\) times the sum of the two logarithmic forms.

## 3. The actual current and the cut of its logarithmic moment

Equation (28) of the fetched source-plane theorem is explicitly in
the kinetic-centered presentation, after conjugating the entire
transfer and every complete source by the same polar unitary. Its
right side is exactly the bracket used in (6). The repaired
source-plane argument retains this bracket and its strictly positive
complete Gram for every nonzero complex electric/magnetic source
combination on the stated domain.

Equation (26) of that input identifies the squared norms of the
complete two-arc columns with
\(N^3Z_N\langle\Phi,\Phi\rangle_t\). Thus applying (5) to each full
output and dividing by that sum proves (6) with no additional volume
factor or selected-state norm. Both thermal arcs, the original
physical partition and every Fock occupation remain.

At \(m=-1/2\), the term \(6\pi/(1+m)\) is exactly \(12\pi\).
At \(\beta=4\log N\), the two logarithms become
\(\log(1+16\log N)\) and \(\log(4\log N)\). This gives precisely (7),
whose limit is zero. There is no assertion of smallness throughout
the finite prefix from these conservative constants.

## 4. One varied link in the complete four-leaf curvature

The original four paths in current_and_ward.md, equation (4), show
that the link \((x+j,i)\) appears in the positive \((i,j)\) leaf
and none of the other three leaves. The lattice sizes in the theorem
avoid any identification of these distinct edges.

Left multiplication of that link by the generator conjugated through
\(U_j(x)^{-1}\) right-multiplies the positive leaf by
\(\exp(-T_a/\beta)\). Its transport coefficient is independent of
the varied link, which is essential for applying (5).
Using \(T_a^2=-I/4\) and cyclicity of the trace gives

\[
 \operatorname{tr}\!\left(T_aU_p e^{-T_a/\beta}\right)
 =\cos(1/(2\beta))\operatorname{tr}(T_aU_p)
   +\sin(1/(2\beta))\,\frac{\operatorname{tr}U_p}{2}.
\]

The sign of the second term is positive. The curvature definition
with coefficient \(1/8\), together with
\(\operatorname{tr}(T_aT_b)=-\delta_{ab}/2\), gives exactly minus
one half of each leaf trace for the real curvature coefficient.
The change of the complete clover is therefore the displayed minus
one-half multiple; the other three leaves are still present.

For any SU(2) plaquette the square of its scalar coefficient plus
the square of the chosen real trace coefficient is at most one.
The norm of their two coefficients in the variation is

\[
 \sqrt{[\cos(1/(2\beta))-1]^2+\sin^2(1/(2\beta))}
 =2\sin(1/(4\beta)).
\]

After the clover factor one half, this proves the exact supremum
used in (11). Gauge invariance of the original physical columns
annuls the uncontracted adjoint trace expectation. It consequently
produces the main term \(-3\sin(1/(2\beta))
\langle\operatorname{tr}U_p/2\rangle/2\) after summing all three
colors, with no color normalization lost.

## 5. The conditional uncertainty constant and its scope

For each unitary translation, subtracting the identity in the two
commutator terms gives (12). The two difference norms on the column
are equal because
\((U^\dagger-I)=-U^\dagger(U-I)\). This holds for an entire normalized
column family by direct-sum Cauchy--Schwarz. The translations and
individual colored multipliers may map into the full kinematic
space; the inequality does not require each daughter to be physical.

The three translation errors have sum of squared norms at most
\(9\langle-\log(K_e/\lambda_0)\rangle/\beta\).
For \(\beta\ge1\), the elementary sine bounds in the manuscript and
the two hypotheses in (8) give:

\[
 \text{main magnitude}\ge\frac{1-\varepsilon}{2\beta},
 \qquad
 \text{replacement error}\le\frac{1-\varepsilon}{4\beta}.
\]

The remaining commutator is therefore at least
\((1-\varepsilon)/(4\beta)\) in magnitude. The sum of (12), followed
by Cauchy--Schwarz over all three colors, has squared upper bound

\[
 \frac{36}{\beta}
 \langle-\log(K_e/\lambda_0)\rangle
 \sum_a\langle(F_{ij}^a)^2\rangle.
\]

Dividing the squared lower bound gives exactly the denominator
\(16\cdot36=576\) in (13). A zero logarithmic moment would force
all three translation differences to vanish and contradict the
strictly positive main term, so the division is justified under (8).

The first hypothesis in (8) is a statement about the literal
plaquette multiplier at this same kinetic cut. Equation (29) of the
source-plane input is expressly potential-centered. I confirm that
the manuscript does not use it to discharge (8). A polar conjugation
of a plaquette multiplier need not be that literal multiplier.
Likewise the complete magnetic CAR identity must be transported
together with its source and state before it can be combined with
(13). An equal-cut result alone gives no lower bound on the original
separated two-arc current.

## Executed verifier and verdict

I ran the frozen verifier independently. All 145 exact assertions
passed: 42 positive Neumann coefficients, two scalar identities for
all-spin bounds, five rational constant checks, 39 complete four-leaf
geometry identities, nine unitary transported links, nine leaf-trace
variations, nine complete-clover variations, nine all-color
reconstructions, 20 complete four-by-twelve magnetic spin/color
checks, and the full periodic link-array count.

The finite link array checks the exact noncommuting four-leaf
geometry. It is not an interacting gauge quadrature. The 42
coefficients support the formula but do not replace the positive
Neumann-integral proof for every order. The representation theorem
itself retains arbitrarily high spin.

**Verdict:** equations (5)--(7) are accepted on their stated full-space
and actual source-plane domains. Equation (13) is accepted with both
same-cut hypotheses (8). The proof does not establish the missing
kinetic-centered plaquette expectation, the original separated
magnetic lower bound, the negative Ward determinant or B08.3.3.
No scoring increment is certified by this review.

**Signed:** ChatGPT GPT-6 Astra Pro, /root/source_integrability, under
Li Botao.
