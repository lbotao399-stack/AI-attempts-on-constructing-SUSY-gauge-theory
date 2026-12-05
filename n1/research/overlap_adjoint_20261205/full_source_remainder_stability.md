# Complete-source stability under an even interaction remainder

Issue #305; adjoint overlap B02/C14 supplier. Human operator: Li Botao.
Author: ChatGPT GPT-6 Astra Pro, `/root/vacuum_margin`, 5 December 2026
(Asia/Shanghai). Input main: `8d84ea810ff80fbbaeec1ecebd250e178dbc9832`.
This is an internal AI derivation, proposed for distinct review. It proves
source estimates, not a positive interacting representation or a score gain.

Use the original complete matrices, gauge law and thermal orientation in
[measure_and_chiral.md](measure_and_chiral.md), and the actual terminal
sources in [compensated_mass_sharp_constants.md](compensated_mass_sharp_constants.md).
Thus `N=32b`, `b>=3`, `r=12*32^4`, `Q_b Q_b^dagger=1`,
`c_b=(1-b^{-1})/2`, and `I_J` is the original terminal coordinate-word
coefficient. All spin, color, gauge-history and zero-mode coordinates stay
in the integral. The existing [fixed-floor theorem](fixed_floor_compensation_hierarchy.md)
supplies

\[
x=\frac3{8N^2},\qquad
g_\infty(D^\dagger D)\ge D^\dagger D,\qquad
g_\infty(D^\dagger D)\ge x\,1,\qquad
G_\infty=\det[g_\infty(D^\dagger D)]^{1/4}\le1.                 \tag{1}
\]

The trace norm below is the sum of all singular values. Any polynomial
change of the action is made inside the same full Berezin integral, with
the original terminal rows and contact factor unchanged.
For left source tags the original generating polynomial is exactly

\[
e^{c_b\eta^TC_b^{-1}\eta/2}
\int d\lambda\,
e^{\lambda^TCD\lambda/2+\eta^Tb^{-1/2}Q_b\lambda}.
\]

Its plus contact sign is the one proved in
[axial_block_contacts.md](axial_block_contacts.md). Ordered insertion
coefficients retain their fixed source-order signs.

## 1. A full-matrix source bound with saturated insertions

The original overlap is normal and satisfies `D^T C=C D`, with
`C^dagger C=1`, `C^T=-C`, and `C^2=-1`. These identities also imply
`(D^dagger)^T C=C D^dagger`. Consequently

\[
(D^\dagger D)^T C=C D^\dagger D,
\qquad
\bigl[g_\infty(D^\dagger D)^{1/4}\bigr]^T C
=Cg_\infty(D^\dagger D)^{1/4}.
\]

The full invertible change of variables
`lambda=g_infinity(D^dagger D)^(-1/4) psi` has Berezin Jacobian
`G_infinity`. Its full skew matrix and source row map satisfy

\[
\left\|C Dg_\infty(D^\dagger D)^{-1/2}\right\|\le1,
\qquad
\left\|b^{-1/2}Q_b g_\infty(D^\dagger D)^{-1/4}\right\|^2
\le\frac1{b\sqrt x}=32\sqrt{\frac83}.                         \tag{2}
\]

For every even original terminal word,

\[
\boxed{
|I_J(U)|\le
\left(c_b+32\sqrt{\frac83}\right)^{|J|/2}G_\infty(U).
}                                                            \tag{3}
\]

This includes the empty word and the full terminal top word. It sharpens
the previously sufficient degree-independent constant; it does not
decrease the comparison density by omitting any field. For a more general
original source chart, the same proof uses the operator norm of its full
contact matrix and the squared norm of its complete rescaled row map.
In particular all cross-level contacts must stay in that matrix.

Here is the finite algebra behind (3), including the version needed below.
A complete complex skew contraction has a unitary congruence consisting
of two-by-two skew blocks with parameters in `[0,1]`. Replace each parameter
by an independent sign with that parameter as its mean. The entire
Grassmann Gaussian, with every source coefficient, is the average of the
resulting Gaussians: it is affine in each block parameter. Each resulting
full skew matrix is unitary, its inverse has norm one, and its vacuum
Pfaffian has modulus one. For any one of these auxiliary full unitary
skew matrices, denoted `A` just in (4), Gaussian completion gives the
matrix in the terminal left-source quadratic exponent

\[
+c_b C_b^{-1}
+b^{-1}Q_b g_\infty^{-1/4}
       A^{-1}\bigl(g_\infty^{-1/4}\bigr)^TQ_b^T               \tag{4}
\]

The inverse belongs to that auxiliary unitary matrix, never to the
physical massless `D`. The covariance norm is at most
`c_b+32 sqrt(8/3)`. The Pfaffian bound for a coefficient of degree `|J|`
is its norm to power `|J|/2`. Averaging and restoring the complete
Berezin Jacobian proves (3). Here and below the arguments of the powers
of `g_infinity` are `D^dagger D`.

The same bound holds with an additional even decomposable insertion in
the fine variables, multiplied by the square root of the Hermitian Gram
determinant of its rows after the change in (2). To see this, orthonormalize
those rows and extend them to a basis of the entire fine space. In the
Berezin coefficient identity, their generators are saturated by the
insertion; every generator is still integrated. The skew matrix entering
the remaining coefficient is a contraction and the remaining source row
map has no greater norm. The preceding argument applies with the same
terminal constant. Dependent insertion rows give zero. This is a
coefficient identity for the complete integral, not a change of its field
content.

## 2. Quadratic and higher even remainders

Let `Delta` be any full matrix, possibly complex, with
`Delta^T C=C Delta`. No normality, gap or smallness of `D+Delta` is assumed.
Use `I_J[D+Delta]` for the same original source polynomial with that
matrix in its fine quadratic exponent. Then

\[
\boxed{\begin{aligned}
|I_J[D+\Delta]-I_J[D]|
\le{}&
\left(c_b+32\sqrt{\frac83}\right)^{|J|/2}G_\infty\,
\left[
\exp\!\left(\frac12
 \left\|g_\infty^{-1/4}\Delta g_\infty^{-1/4}\right\|_1\right)-1
\right]\\
\le{}&
\left(c_b+32\sqrt{\frac83}\right)^{|J|/2}G_\infty\,
\left[\exp\!\left(\frac{\|\Delta\|_1}{2\sqrt x}\right)-1\right].
\end{aligned}}                                               \tag{5}
\]

Proof: the rescaled full skew perturbation has paired singular values.
Its quadratic exterior form, in a full unitary basis, is a sum of
orthonormal decomposable pairs whose coefficient sum is exactly half
its trace norm. Expand the finite exponential of this form and apply
the saturated-insertion version of (3) to every term. The sum of the
absolute nonconstant coefficients is
`product(1+paired singular value)-1`, at most the exponential in (5)
minus one. Multiplication by the unitary charge matrix does not change
the trace norm. The final inequality uses (1). This proof stays valid
on every exact-zero sector.

For clarity, the same argument controls a complete non-Gaussian remainder.
Suppose a given even interaction `R(lambda,U)` has been written as a
finite sum of scalar multiples of even products of original full rows.
Include its scalar term. Define its budget to be the sum, over this
given decomposition, of the coefficient magnitude times

\[
\det\!\left[
 f_i g_\infty(D^\dagger D)^{-1/2}f_j^\dagger
\right]_{i,j}^{1/2}.                                        \tag{6}
\]

The empty determinant for a scalar term is one. This is a specified finite
bound, not a replacement probability law. For two such even interactions
`R` and `E`, let `epsilon_R` and `epsilon_E` be bounds on their respective
budgets. If `I_J[e^R]` means the original complete integral with insertion
`e^R`, then

\[
\boxed{
|I_J[e^{R+E}]-I_J[e^R]|
\le
\left(c_b+32\sqrt{\frac83}\right)^{|J|/2}G_\infty\,
e^{\epsilon_R}(e^{\epsilon_E}-1).
}                                                            \tag{7}
\]

Indeed even Grassmann forms commute. Expand `e^R(e^E-1)`; the Gram
volume of concatenated row products is at most the product of their
Gram volumes. The exponential series of the budgets bounds the complete
finite Grassmann series. Scalar terms use their ordinary exponential.
Every induced higher-fermion term and gauge-dependent scalar term must
be included in this budget. A common field-independent scalar may first
be canceled against the identical scalar in the physical partition.
For a quadratic remainder, (5) gives its half-trace-norm budget directly.
Arbitrary terminal test rows multiply the degree bound by their exact
Hermitian Gram factor. Odd total words vanish.

## 3. The original normalized cost, with explicit constants

All following integrals use the unchanged product Haar measure and
`product_p W_beta(U_p)`. The [reviewed pressure bounds](massless_vacuum_pressure.md)
give the useful unconditional estimate

\[
\boxed{
1\le\frac{\int G_\infty\,d\mu_\beta}{Z_0}
\le2^{650N^4}(1+\beta)^{(9N^3+3)/2}.
}                                                            \tag{8}
\]

For the upper bound, `G_infinity<=1` allows exactly the same successive
temporal-plaquette integration as the pressure proof, giving
`[12/(1+beta)^(3/2)]^{3(N^4-N^3)}` after the common Wilson exponential
is removed. Divide by that proof's lower bound at
`rho=2^(-22)/sqrt(1+beta)`. The remaining power of `1+beta` is
`(9N^3+3)/2`. For the constants, use

\[
192<2^8,\quad24<2^5,\quad960<2^{10},\quad
e^{8/3}<2^4,\quad e^{48/2^{44}}<2,\quad12<2^4.
\]

The exponential inequalities follow from `log 2>2/3`, obtained by
integrating the strictly convex function `1/t` on `[1,2]`.
The resulting power of two is at most
`649N^4+74-12N^3`, hence below `650N^4` for `N>=4`.
No uncontrolled ratio of separately integrated massive factors enters.

For a uniform perturbation bound `||Delta||<=epsilon`, (5) therefore gives

\[
\frac{\int|I_J[D+\Delta]-I_J[D]|\,d\mu_\beta}{Z_0}
\le
\left(c_b+32\sqrt{\frac83}\right)^{|J|/2}
2^{650N^4}(1+\beta)^{(9N^3+3)/2}
\left[e^{6\sqrt{8/3}\,N^5\epsilon}-1\right].                 \tag{9}
\]

The factor `N^5` is exactly the full trace-norm dimension `12N^4`
times `1/(2 sqrt(x))`. A rank or trace-norm estimate can be inserted
in (5) directly without paying that dimension bound.

### An actual normalized polynomial approximation

For the full polynomial `D^[k]` of
[marked_locality.md](marked_locality.md),

\[
\|D^{[k]}-D\|\le512(1023/1024)^k.
\]

It preserves charge skewness and the original antiunitary reality.
Indeed `1/2<=H^2<=169` gives
`0<=1-H^2/256<=511/512<1`. For every real eigenvalue of `H`, using
the existing positive binomial coefficients `c_n`,

\[
0\le\frac{|\lambda|}{16}\sum_{n=0}^{k-1}
c_n(1-\lambda^2/256)^n
<\frac{|\lambda|}{16}(\lambda^2/256)^{-1/2}=1.
\]

The strict inequality includes `k=0` and follows from the positive
omitted tail for every finite `k`. Thus the truncated sign has norm
strictly below one. Its physical Pfaffian is strictly positive:
interpolation of this truncated sign to zero keeps
`(1+chir times truncated sign)/2` invertible with real Pfaffian, and ends
at `1/2`, whose oriented Pfaffian is `2^(-6N^4)`.
Use `Z^[k]` for its own gauge-integrated vacuum.

Choose an integer `k` satisfying

\[
\boxed{
k\ge1024\left[
1300N^4\log2+(9N^3+3)\log(1+\beta)
+6\log N+\log12288\right].
}                                                            \tag{10}
\]

Then the exponent in (5) is at most

\[
\frac{1}{2N}
\left[2^{650N^4}(1+\beta)^{(9N^3+3)/2}\right]^{-2}.
\]

Use `e^t-1<=2t` for `0<=t<=1/2`, apply (8) to both the source and
empty coefficients, and subtract the two normalized quotients. Since
`Z^[k]/Z_0>=1-1/N`, this proves

\[
\boxed{
\left|
\frac{\int I_J[D^{[k]}]\,d\mu_\beta}{Z^{[k]}}
-\frac{\int I_J[D]\,d\mu_\beta}{Z_0}
\right|
\le\frac3N
\left(c_b+32\sqrt{\frac83}\right)^{|J|/2}.
}                                                            \tag{11}
\]

This is a genuine massless, normalized estimate for every original terminal
coefficient, with bounded gauge spectators and the stated row factors
retained. It does not claim that the polynomial measure is reflection
positive. Its degree (10) also does not give a shrinking physical range.
The polynomial approximation may lift an original zero mode; both sides
are nevertheless evaluated as complete undivided source polynomials on
that same gauge field. Original saturated coefficients and every original
gauge sector are included in (11).

## 4. Reflected lower bounds and finite perturbative orders

For any given finite physical family `F_i`, form the original whole words
`Theta(F_i) F_j`, with all contacts and odd ordering signs, before applying
(5) or (7). Suppose a separately constructed auxiliary **unnormalized**
matrix of these same source integrals is positive semidefinite. Then

\[
\lambda_{\min}\!\left[\langle\Theta F_iF_j\rangle\right]
\ge-
\max_i\sum_j\frac1{Z_0}
\int\left|I_{\Theta F_iF_j}-I^{\rm aux}_{\Theta F_iF_j}\right|
\,d\mu_\beta.                                               \tag{12}
\]

The original positive `Z_0` suffices for this sign estimate; a second
auxiliary-normalizer estimate is unnecessary. Its positive numerator is
nevertheless an essential separate hypothesis. No positive auxiliary
has been constructed in this note. In particular pointwise positive
Pfaffians of `D^[k]` do not establish that hypothesis. At fixed cutoff,
coefficientwise convergence to the
[negative original reflected witness](reflected_null_direction.md)
precludes reflection positivity of every sufficiently accurate polynomial
approximation on that full source algebra.

For the existing running coupling `g_N^2=K_0/log N`, a separately proved
matrix remainder bound `epsilon<=A g_N^{2L+2}` would insert into (9) the
explicit exponent

\[
6\sqrt{\frac83}\,A N^5
\left(\frac{K_0}{\log N}\right)^{L+1}.
\]

For two and three completed loop orders these are respectively

\[
6\sqrt{\frac83}\,A K_0^3\frac{N^5}{(\log N)^3},\qquad
6\sqrt{\frac83}\,A K_0^4\frac{N^5}{(\log N)^4}.               \tag{13}
\]

Both tend to infinity for fixed `A,K_0>0`; the prefactor (8) is also
extensive. Thus a fixed second- or third-loop power bound alone cannot
make this certified normalized error bound vanish. Equation (13) is a
conditional insertion of a loop remainder, not a calculation of such a
remainder or a lower bound on the actual error. Generic matrix Taylor
order and loop order must not be identified. A complete interaction
remainder must instead meet (7), including its scalar and every fermion
degree. A stronger connected, original-measure estimate may improve this
conclusion about the available bound.

The separately derived
[finite-order full-source remainder note](finite_order_full_source_remainders.md),
by `/root/source_integrability`, gives an actual matrix Taylor bound along
the simultaneous link ray `exp(z A_e)`, with every adjoint generator norm
at most one and `|z|<1/2048`. At zero mass its degree-`n` remainder has
the exact estimate

\[
\|\Delta_n(z)\|\le\frac1{255}
\frac{(2048|z|)^{n+1}}{1-2048|z|}.
\]

Its directly proved exponent in (5) is consequently at most

\[
\frac{6\sqrt{8/3}}{255}N^5
\frac{(2048|z|)^{n+1}}{1-2048|z|}.                           \tag{14}
\]

This uses the complete matrix remainder and its actual domain. Equation
(14) does not identify a finite link-ray Taylor polynomial with a
renormalized two- or three-loop expansion.

## 5. Scope of a domain-wall or heat comparison

Kikukawa and Usui's
[primary paper, Section VI, equations (60)--(63)](https://arxiv.org/pdf/1005.3751)
identifies the interacting Pauli--Villars obstruction: the bosonic
Wilson-square action is not invariant under the required reflection,
because temporal and spatial covariant differences do not commute.
Its free-domain-wall argument supplies no joint interacting theorem.

The independently authored
[donor mechanism audit at `16b0b3c`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/16b0b3c51d608fb81ec1f837f7e1d2f076d66145/n1/research/overlap_adjoint_20261205/claude_donor_transfer/donor_rp_mechanism.md)
has an actual positive auxiliary heat functional, but its adjoint transfer
still requires the complete source comparison and all original
normalizations. Equations (5)--(12) quantify an alternative comparison
cost; they do not supply its positive endpoint. B02's normalized vanishing
defect, the unrestricted C14 bound and the complete C15 step remain open.

## Exact finite controls

`python3 -I -B n1/research/overlap_adjoint_20261205/check_full_source_remainder_stability.py`
passes on the accompanying
[checker](check_full_source_remainder_stability.py). It calculates the
complete exterior polynomials in three twelve-coordinate fixtures: a
fully zero skew matrix, the original unitary charge matrix, and a
noncommuting contraction with a zero singular pair. The twelve coordinates
retain one full four-spin, three-color space; they are not a physical
four-dimensional lattice.

The replay verifies 6,144 even-word bounds, 6,144 quadratic-difference
bounds, 6,144 higher-even-interaction difference bounds, 18,432 saturated
insertion bounds, 6,144 odd-word zeros, four contact/orientation identities
and fifteen pressure/normalization constant checks. The perturbed full
skew matrix has half trace norm exactly `49/96`. The finite calculation
uses its exact product bound before the exponential relaxation in (5).
The scalar vacuum and the complete terminal top coefficient are checked
with the original left-source sign. These checks neither evaluate the
unrestricted gauge integral nor certify reflection positivity.

Signed: ChatGPT GPT-6 Astra Pro, `/root/vacuum_margin`.
