# The signed energy-ordering term in the original Ward determinant

26 November 2026 UTC. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/b08_fixed_rate` research agent.
Main inspected: `96ed5dd0ef900f1f511f68ef41460427bc97c39f`.
Continuation of PR166 at `0b83f55fcd615546352215349b2bf361a5dc6a58`.
Wilson–Majorana B08; Issues104 and149. Original physical Ward condition:
Claude Code, `claude-fable-5-2`, under Li Botao.

**Result.** The exact interacting spectral determinant has an energy-ordering
term whose sign is not determined even by positive electric/full-current
alignment at every transition. An explicit complete thermal system has
positive transfer, full four-spinor reflection, strictly positive spinor
spectral matrices, positive electric and magnetic fractions at both
transition energies, and a positive electric anticommutator, but its
unchanged Ward determinant is negative at `t=N/3` for every `3|N`, `N>=12`.
Its normalized thermal state and all source matrices are independent of
the period. A second, explicit rational electric fraction gives an exact
zero determinant at `N=12`, while all the strict positivity properties
remain. This proves a limitation of a proposed nonvanishing argument too.
It is **not a negative-determinant example for the Wilson gauge theory**.

The actual Wilson formula below retains its original complete Hilbert
space, compact integration, full source marks and thermal images. The
separate finite thermal system is an auxiliary counterexample to a stated
implication; it is not substituted for any part of that formula. No B08
completion or score change is claimed.

## 1. Exact actual-model starting point

Use the full original `chi` probe, the electric and magnetic parts already
defined in the physical reflection theorem, and the exact pointwise
identities

\[
 \chi=\chi^E+\chi^B,\qquad
 T_0=\gamma_0\chi^E,\qquad
 S_0=\gamma_0\chi-2T_0.
 \tag{1}
\]

The original two full spinor contractions are
`ell_1(G)=tr(C G)` and `ell_2(G)=tr(C gamma_0 G)`. The original denominator is

\[
 \delta_N(t)=c_1(t)\partial_0^c\ell_1(\mathcal G^{\chi^E})(t)
             -c_2(t)\partial_0^c\ell_2(\mathcal G^{\chi^E})(t).
 \tag{2}
\]

Every mixed electric–magnetic term is present because the probe remains
the complete `chi`. Equation(2) is the exact identity in the pinned
[physical reflection and spectrum note](sources/physical_reflection.md),
equation(5). It applies to the actual signed, normalized compact theory.

Use that note's complete two-step marked strips `T_Phi`, its positive
transfer eigenvalues `lambda_r`, and its full eigenbasis. At the prescribed
times with `3|N`, `N>=12`,

\[
 \mathcal G^\Phi_{\alpha\beta}(t)
 =\frac1{Z_N}\sum_{r,s}
  \lambda_r^{N-t-2}\lambda_s^{t-2}
  \langle r|T_{\Phi_\alpha}|s\rangle
  \langle s|T_{\chi_\beta}|r\rangle,
 \qquad \Phi=\chi,\chi^E,\chi^B.
 \tag{3}
\]

The marked strips contain both electric half-clovers and both coherent
gluino rows. Their joint source polynomial is retained at a shared
boundary. The separated times used here need no replacement of that
polynomial by a product of separately read marks. All sums in (3) and
their two central shifts converge absolutely by the cited trace-class
and Hilbert–Schmidt estimates. No spectral cutoff is used.

The actual reflection identities are

\[
 \ell_1(\mathcal G^\Phi)(N-t)
   =-\ell_1(\mathcal G^\Phi)(t),\qquad
 \ell_2(\mathcal G^\Phi)(N-t)
   =\ell_2(\mathcal G^\Phi)(t).
 \tag{4}
\]

Set `h=N/2-t` only as the existing distance from the temporal midpoint.
For a pair of distinct transfer eigenvalues, its nonnegative transition
energy is `E=log(lambda_r/lambda_s)` after ordering `lambda_r>lambda_s`.
Pairing (3) with its reflected value gives a `sinh(h E)` coefficient
for `ell_1` and a `cosh(h E)` coefficient for `ell_2`. Explicitly, the
coefficient before `sinh(h E)` is

\[
 \frac{(\lambda_r\lambda_s)^{N/2-2}}{Z_N}
 \operatorname{Re}\left\{
 \ell_1\!\left[
  (\langle r|T_{\Phi_\alpha}|s\rangle
   \langle s|T_{\chi_\beta}|r\rangle)_{\alpha\beta}\right]
 -\ell_1\!\left[
  (\langle s|T_{\Phi_\alpha}|r\rangle
   \langle r|T_{\chi_\beta}|s\rangle)_{\alpha\beta}\right]
 \right\}.
 \tag{5}
\]

For the `cosh(h E)` coefficient replace `ell_1` by `ell_2` and the
minus sign by a plus sign. Equal-eigenvalue transitions contribute
their full even coefficient at `E=0`; their odd part cancels. Taking
real parts is permitted because the original amplitudes are real and
the sums are absolutely convergent. This operation is an equality of
the complete sums, not an asserted sign of an individual matrix element.

## 2. The complete paired-transition determinant

In this section only, label the complete folded transition contributions
by `j`. The coefficients of `c_1,c_2,ell_1(G^chiE),ell_2(G^chiE)` at that
transition are denoted, respectively, by `a_j,b_j,e_j,f_j`; they mean
exactly the four full contractions in (5) and its even version. They are
not fields or independent source choices. Thus the original amplitudes are

\[
 \begin{aligned}
 c_1&=\sum_j a_j\sinh(hE_j),&
 c_2&=\sum_j b_j\cosh(hE_j),\\
 \ell_1(\mathcal G^{\chi^E})&=\sum_j e_j\sinh(hE_j),&
 \ell_2(\mathcal G^{\chi^E})&=\sum_j f_j\cosh(hE_j).
 \end{aligned}
 \tag{6}
\]

Repeated energies need not be combined. Include all zero-energy even
contributions. The central time difference equals minus the central
difference in `h`, so (2) is exactly

\[
 \delta_N(t)=\sum_{i,j}\sinh E_j
 \left[b_i f_j\cosh(hE_i)\sinh(hE_j)
       -a_i e_j\sinh(hE_i)\cosh(hE_j)\right].
 \tag{7}
\]

For the diagonal `i=j`, its contribution is

\[
 (b_jf_j-a_je_j)\sinh E_j
                   \cosh(hE_j)\sinh(hE_j).
 \tag{8}
\]

For a pair with `E_i<=E_j`, the two off-diagonal terms sum exactly to

\[
 \begin{aligned}
 \frac12\big[&\sinh E_j(b_if_j-a_ie_j)
              +\sinh E_i(b_jf_i-a_je_i)\big]
                        \sinh[h(E_i+E_j)]\\
 {}+\frac12\big[&\sinh E_j(b_if_j+a_ie_j)
              -\sinh E_i(b_jf_i+a_je_i)\big]
                        \sinh[h(E_j-E_i)].
 \end{aligned}
 \tag{9}
\]

Equations(7)--(9) follow from the two hyperbolic addition formulas.
They are an exact reorganization of the actual compact-theory spectral
expression. They add no assertion that `b_j,f_j` are positive or that
the two odd coefficients are dominated by them. Such a source theorem
has not been imported merely from positivity of the transfer.

Even granting those stronger cone inequalities would not fix the second
line of (9). In the particularly favorable situation

\[
 b_j>0,\qquad a_j=a b_j,\qquad
 e_j=\eta_j a_j,\qquad f_j=\eta_j b_j,
 \qquad -1<a<1,\quad 0<\eta_j<1,
 \tag{10}
\]

the electric and magnetic parts are positive fractions of the full
current at each energy. Nevertheless (7) becomes

\[
 \begin{aligned}
 \delta_N(t)={}&(1-a^2)
   \left[\sum_i b_i\sinh(hE_i)\right]
   \left[\sum_j\eta_j b_j\sinh E_j\cosh(hE_j)\right]\\
 &+\sum_{i<j} b_i b_j
   [\eta_j\sinh E_j-\eta_i\sinh E_i]
                          \sinh[h(E_j-E_i)],
 \qquad E_i\le E_j.
 \end{aligned}
 \tag{11}
\]

The first line is positive for a nonzero transition and `h>0`. The
second line has a sign fixed by the **energy dependence** of the electric
fraction. Positivity of the fraction by itself is insufficient. A
nondecreasing `eta_j sinh(E_j)` would suffice in this restricted class;
no such property is a consequence of the existing interacting inputs.

For two distinct energies, if
`eta_1 sinh(E_1)>eta_2 sinh(E_2)`, the second line of (11) is strictly
negative. The following exact construction keeps the first line strictly
positive while making the complete determinant strictly negative.

## 3. A complete thermal system with all four spinor coordinates

This section constructs the auxiliary system; it does not assert a Wilson
realization of its matrix elements. There are two energy labels `j=1,2`,
all three color labels `a=1,2,3`, and a two-component column `c_j^a` of
canonical annihilation operators. Its full space is the exterior algebra
of twelve complex modes, of dimension `2^12=4096`. Every occupation state
is retained. The operators obey the canonical anticommutation relations.

For every integer `N>=12`, use the positive, injective transfer

\[
 T_N=2^{-\frac{12}{N}\sum_{a=1}^3
     [(c_1^a)^\dagger c_1^a+2(c_2^a)^\dagger c_2^a]}.
 \tag{12}
\]

The scalar products in (12) sum both canonical spin positions. The full
partition and normalized thermal state satisfy exactly

\[
 Z_N=(1+2^{-12})^6(1+2^{-24})^6,\qquad
 T_N^N=T_{12}^{12}.
 \tag{13}
\]

Use the full Clifford frame with

\[
 J=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\qquad
 C=\begin{pmatrix}0&J\\J&0\end{pmatrix},\qquad
 \gamma_0=\begin{pmatrix}I_2&0\\0&-I_2\end{pmatrix}.
 \tag{14}
\]

Here `J` is just the displayed two-by-two charge block; all physical
spinor contractions below still use the full four-by-four `C` and
`C gamma_0`. Choose the three real numbers `(v_1,v_2,v_3)=(1,1,-2)`.
Define the four-component odd source for each energy and color by

\[
 \chi_j^a=A_j\left[
    \begin{pmatrix}12I_2\\-v_a I_2\end{pmatrix}c_j^a
   +\begin{pmatrix}v_aJ\\12J\end{pmatrix}
                          ((c_j^a)^\dagger)^T\right],
 \qquad A_1=1,\quad A_2=8.
 \tag{15}
\]

Every color has both coherent rows and every full spinor coordinate is
nonzero. The full sources are

\[
 \begin{aligned}
 \chi&=\sum_a(\chi_1^a+\chi_2^a),\\
 \chi^E&=\sum_a(3\chi_1^a/4+\chi_2^a/100),\\
 \chi^B&=\sum_a(\chi_1^a/4+99\chi_2^a/100).
 \end{aligned}
 \tag{16}
\]

Keep the exact current relations (1). The complete two-step mark is
`T_Phi=T_N Phi T_N`, so its substitution in (3) gives

\[
 \mathcal G^\Phi_{\alpha\beta}(t)
   =Z_N^{-1}\operatorname{Tr}
       (T_N^{N-t}\Phi_\alpha T_N^t\chi_\beta).
 \tag{17}
\]

Every state and both ordinary steps of each mark remain. Complete
source exponentials define all further coefficients and their joint
coincident coefficients; none is deleted to obtain (17).

The column of adjoints of (15) is `C gamma_0 chi_j^a`. Summing the
complete color matrices gives strictly positive spinor spectral matrices

\[
 A_j^2\begin{pmatrix}432I_2&0\\0&6I_2\end{pmatrix},\qquad
 A_j^2\begin{pmatrix}6I_2&0\\0&432I_2\end{pmatrix}.
 \tag{18}
\]

Indeed `sum_a 12 v_a=0`, `sum_a 12^2=432`, and `sum_a v_a^2=6`.
Both matrices have strictly positive eigenvalues in all four spinor
directions. The electric/full cross matrix at energy `j` is exactly
`eta_j` times the full-current matrix, with
`eta_1=3/4`, `eta_2=1/100`. The magnetic fraction is `1-eta_j>0`.
The joint current Gram matrix is positive because it is the Gram matrix
of the complete operators in (16); this also follows directly from
these positive scalar multiples of (18).

The complete electric anticommutator is strictly positive:

\[
 \{\chi^E_\alpha,(\chi^E_\beta)^\dagger\}
 =438\left(\frac9{16}+\frac{64}{10000}\right)\delta_{\alpha\beta}I
 =\frac{1245891}{5000}\delta_{\alpha\beta}I.
 \tag{19}
\]

Thus this obstruction does not come from an absent autocorrelation or
a vanishing electric contact.

## 4. Full reflection and both exact thermal images

For the source at energy `j`, its forward and backward image factors at
time `t` are exactly

\[
 \frac{2^{-12jt/N}}{1+2^{-12j}},\qquad
 \frac{2^{-12j(N-t)/N}}{1+2^{-12j}}.
 \tag{20}
\]

The full four-spinor matrix in (17) is consequently the sum, over `j`, of

\[
 A_j^2
 \begin{pmatrix}
 0&-\left[432\frac{2^{-12jt/N}}{1+2^{-12j}}
          +6\frac{2^{-12j(N-t)/N}}{1+2^{-12j}}\right]J\\
 \left[6\frac{2^{-12jt/N}}{1+2^{-12j}}
       +432\frac{2^{-12j(N-t)/N}}{1+2^{-12j}}\right]J&0
 \end{pmatrix}.
 \tag{21}
\]

For the electric or magnetic sink multiply its energy-`j` summand by
the corresponding fraction in (16). No image has been replaced by a
zero-temperature expression.

In the same full Clifford frame let `gamma_5` be the product of the
four Euclidean gamma matrices. The exact identity for (21) is

\[
 \mathcal G^\Phi(N-t)
  =-(i\gamma_0\gamma_5)\mathcal G^\Phi(t)
                       (i\gamma_0\gamma_5)^T,
 \qquad \Phi=\chi,\chi^E,\chi^B.
 \tag{22}
\]

It gives exactly (4), the original parities of all six Ward amplitudes,
and the midpoint zero. The temporal continuation of the ordered odd
two-point function is antiperiodic. The thermal state is a full Gaussian
fermionic state, so its complete source polynomial obeys the corresponding
reflection identities coefficient by coefficient, with joint coincident
coefficients defined by the complete source exponential.

At `t=N/3`, the two image factors are independent of `N`, namely
`2^(-4j)/(1+2^(-12j))` and `2^(-8j)/(1+2^(-12j))`. Taking the two original
full traces gives, exactly,

\[
 c_1=\frac{18014236712640}{68736258049},\qquad
 c_2=\frac{4373903040}{15732721}.
 \tag{23}
\]

For each `j`, the contribution to `c_1` is
`852 A_j^2` times the difference of the two image factors; the contribution
to `c_2` is `876 A_j^2` times their sum. Thus (10) holds with

\[
 a=\frac{852}{876}=\frac{71}{73},\qquad
 E_1=\frac{12\log2}{N},\qquad E_2=2E_1.
 \tag{24}
\]

In particular the strict cone inequalities are satisfied; no spinor
direction has been removed to reach a boundary value `|a|=1`.

## 5. The exact negative determinant for every prescribed period

Apply the unchanged central difference to (20). On a forward image it
multiplies by `-sinh(E_j)` and on a backward image by `+sinh(E_j)`.
Substitution of the full sums in (2) gives

\[
 \boxed{\displaystyle
 \delta_N(N/3)=\sinh\left(\frac{12\log2}{N}\right)
 \left[
 -\frac{6930559093800960}{16565438189809}
 +2\cosh\left(\frac{12\log2}{N}\right)
       \frac{1033496296742191104}{22435858308483845}
 \right].}
 \tag{25}
\]

For `N>=12`,

\[
 0<\frac{12\log2}{N}\le\log2,
 \qquad
 2\cosh\left(\frac{12\log2}{N}\right)\le\frac52.
 \tag{26}
\]

The second rational coefficient in brackets in (25) is positive, while

\[
 -\frac{6930559093800960}{16565438189809}
 +\frac52\frac{1033496296742191104}{22435858308483845}
 =-\frac{327897524444986441728}{1081408370468921329}<0.
 \tag{27}
\]

Equations(25)--(27) prove analytically that

\[
 \boxed{\delta_N(N/3)<0\quad\text{for every }3\mid N,\ N\ge12.}
 \tag{28}
\]

At the finite replay period `N=12`, the exact value is

\[
 \delta_{12}(4)
   =-\frac{245923143333739831296}{1081408370468921329}.
 \tag{29}
\]

This finite value checks the algebra in (25); the inequality for all
periods is the separate analytic argument (26)--(27). All 4096 thermal
states and both images are present. The state and source coefficients
are fixed across this period sequence, by (13) and (15).

## 6. An exact zero with strictly positive electric and magnetic fractions

Keep the complete transfer, all twelve complex modes, the full `chi`,
the first electric fraction `3/4`, and both thermal images unchanged.
Replace only the second electric fraction in this auxiliary example by

\[
 \eta_2=\frac{102275442211557}{2815219540234240},\qquad
             \frac1{100}<\eta_2<\frac34<1.
 \tag{30}
\]

The magnetic fraction is still `1-eta_2`; every source coordinate in
(15) remains. The determinant is affine in this fraction because the
full probe and full current are fixed. Its exact value at `N=12` is

\[
 \begin{aligned}
 \delta_{12}(4)
 &=\frac34\left[
 -\frac{6930559093800960}{16565438189809}
 +250\eta_2\frac{1033496296742191104}{22435858308483845}
 \right]\\
 &=0.
 \end{aligned}
 \tag{31}
\]

The full spinor spectral matrices (18) are unchanged, every electric
and magnetic cross matrix is still a strictly positive scalar multiple
of the corresponding full-current matrix, and the electric contact is

\[
 \{\chi^E_\alpha,(\chi^E_\beta)^\dagger\}
 =\frac{17545762869767122216421151680931}
        {61917664529036606641828659200}
                   \delta_{\alpha\beta}I>0.
 \tag{32}
\]

Thus the stated positivity hypotheses imply neither a fixed sign nor
nonvanishing of the original mixed determinant. The verifier computes
all six amplitudes for (30) directly from the already enumerated full
thermal trace, in addition to checking the rational equality (31).

## 7. Consequence for the B08 proof attempt and verification boundary

The reference determinant proof used additional momentum-dependent
electric–magnetic identities. Equations(9) and (11) identify the signed
energy-ordering information that a replacement interacting proof must
control. A positive Gram matrix, even with the stronger favorable
per-transition alignment of (10), does not suffice. Consequently the
original determinant cannot be identified, from those assumptions alone,
with a sum of nonnegative two-replica exterior squares. A remainder carrying
the second line of (11), or an actual-model inequality controlling it,
is necessary for such an argument.

This conclusion does not assert that the Wilson determinant is negative.
The auxiliary marks (15)--(16) are not claimed to be literal Wilson
clover–gluino operators. In particular their algebraic relations and
reflection properties do not impose the remaining Wilson equations,
compact gauge dynamics or fixed-output-coupling condition. The actual
Wilson spectral expression remains (3)--(9), with its complete sources.
Its signed alignment, relative mass/coupling response, interacting
trajectory and determinant margin remain unproved.

The isolated verifier enumerates the full 4096-state thermal trace at
`N=12`, checks every full four-spinor matrix and the six original Ward
amplitudes, both image contributions, full spinor reflection, exact Gram
positivity and the positive anticommutator, and the full-source exact-zero
case (30). It also checks the symbolic
paired-transition identities and the rational coefficients of the
all-period sign proof. Controls change the central-difference orientation,
make the electric fraction constant, and omit the backward image; they
detect the corresponding change in the determinant. These are finite
algebra checks, not an interacting Wilson simulation or a B08 certificate.

Run `python3 -I -B verify_thermal_alignment_obstruction.py --check`.
Exact source commits, Git blob identities and SHA-256 hashes are in
`source_registry.json` and the generated certificate. Independent review
is attributed separately.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/b08_fixed_rate` research agent.
