# Complete-history exchange and its actual-current remainder

1 December 2026, Asia/Shanghai. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/history_exchange`.
Issue 149, task `cliff40-15`, original Wilson–Majorana B08.3.
Input: `58e42f1cb86ce746158e9692ccaf0b878162cd7d`.

**Result.** The complete positive-moment difference is the tensor
contraction (1). Exchanging only the gamma-zero-weighted transfer
histories leaves a complete source determinant and an operator with
both signs. The source's physical parity transformation does not
remove that determinant. Equations (6)–(8) give a remainder bound for
the existing full electric trial, using the actual current norm and
three original thermal separations. No physical trial value, signed
anchor, mass bracket or determinant margin is evaluated here.

## 1. Exact tensor contraction of the two complete histories

Retain the original family

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad |m|\le1/2592,
\quad \beta_N=4\log N,\quad J=\lceil64\log N\rceil-2.
\]

The original transfer, complete current and electric mark are
\(T,T_\chi,T_{\chi^E}\). Every occurrence of either mark below means
the complete four-spinor source, including both electric boundaries,
the intervening density and all ordered source contacts. Tensor
products join the four-spinor output spaces of the two independent
histories. The symbol \(1\) within a tensor product is the identity
on that complete output space. No spinor component is selected.

Use the inherited transfer eigenvalues \(\lambda_r>0\), common
momenta \(p_r\), and \(E_{rs}=\log(\lambda_r/\lambda_s)>0\)
when \(\lambda_r>\lambda_s\). The [complete spectral identity][spectral]
gives, without a division by any current matrix element,

\[
\begin{aligned}
\frac{P}{(Z_Nc_2)^2}
={}&\sum_{p_1,p_2}
\sum_{\substack{r_1,s_1:\ p_{r_1}=p_{s_1}=p_1\\
                    \lambda_{r_1}>\lambda_{s_1}}}
\sum_{\substack{r_2,s_2:\ p_{r_2}=p_{s_2}=p_2\\
                    \lambda_{r_2}>\lambda_{s_2}}}
\frac{2(\lambda_{r_1}\lambda_{s_1})^{(N-4)/2}
        (\lambda_{r_2}\lambda_{s_2})^{(N-4)/2}
        \cosh(tE_{r_1s_1}/2)\cosh(tE_{r_2s_2}/2)}
     {N^6Z_N^2c_2^2}
\sinh E_{r_1s_1}\sinh E_{r_2s_2}
\\[-2pt]
&\quad\times\operatorname{Re}\Bigg[
 \big(\langle r_1|T_\chi|s_1\rangle
       \otimes\langle r_2|T_\chi|s_2\rangle\big)^\dagger
 \Big\{
 \tanh(tE_{r_1s_1}/2)(1\otimes\gamma_0)
 -\tanh(tE_{r_2s_2}/2)(\gamma_0\otimes1)
 \Big\}
\\
&\hspace{63pt}\times
 \Big\{
 \langle r_1|T_\chi|s_1\rangle
       \otimes\langle r_2|T_{\chi^E}|s_2\rangle
 -\langle r_1|T_{\chi^E}|s_1\rangle
       \otimes\langle r_2|T_\chi|s_2\rangle
 \Big\}\Bigg].
\end{aligned}
\tag{1}
\]

To verify (1), multiply its two braces. The first term is
\(\tanh(tE_{r_1s_1}/2)\) times the first current norm times the
second gamma-zero electric contraction. The second is its negative
times the first ordinary electric contraction times the second
gamma-zero current contraction. The last two are the exchanged
pair with their original signs. These are precisely the four
nondivided terms of equation (4) in [the pinned spectral calculation][spectral].
The two hyperbolic cosines restore both original arc weights.
The point-probe coefficient is \(N^{-3}\) in each history, giving
the displayed \(N^{-6}\). The two state sums and the two momentum
sums remain independent.

Equal transfer eigenvalues have zero centered derivative in (1).
Their complete ordered contributions remain in \(c_2\) and in the
source norms used below. Vanishing current matrix elements are also
harmless in (1); the relevant tensor contracts to zero without division.

At mass zero, let \(M_+\) and \(M_-\) mean respectively the first
and last four full integrated squares in equation (5) of the
[paired-insertion moment calculation][moment], including every
nonconstant insertion pair, its factorial coefficient, the ordered
slab domain and the full positive Wilson weight. The exact finite
axial sums in that calculation imply

\[
M_+-M_-=8P(0).
\tag{2}
\]

Thus eight times (1), at the same mass zero, is a transfer
representation of that complete moment difference. This uses the
coherent finite insertion sum before estimation. It does not replace
the inserted Wilson polynomial by a positive scalar, remove scalar
contacts, or evaluate individual insertion degrees independently.

## 2. What exchanging the gamma-zero history actually leaves

Move the two cosines in (1) into its middle brace. The operator in
that brace is exactly

\[
\sinh(tE_{r_1s_1}/2)\cosh(tE_{r_2s_2}/2)(1\otimes\gamma_0)
-\cosh(tE_{r_1s_1}/2)\sinh(tE_{r_2s_2}/2)(\gamma_0\otimes1).
\tag{3}
\]

The two tensor factors commute, are Hermitian and square to the
identity. On the complete four-spinor tensor product the exact
eigenvalues of (3), each with multiplicity four before accidental
coincidences, are

\[
\begin{gathered}
 \sinh\!\left[\frac t2(E_{r_1s_1}-E_{r_2s_2})\right],\qquad
-\sinh\!\left[\frac t2(E_{r_1s_1}-E_{r_2s_2})\right],\\
 \sinh\!\left[\frac t2(E_{r_1s_1}+E_{r_2s_2})\right],\qquad
-\sinh\!\left[\frac t2(E_{r_1s_1}+E_{r_2s_2})\right].
\end{gathered}
\tag{4}
\]

At equal positive gaps, the zero eigenvalue has multiplicity eight,
and the remaining eigenvalues are
\(+\sinh(tE_{r_1s_1})\) and \(-\sinh(tE_{r_1s_1})\), each
with multiplicity four. Therefore a factor depending only on the
difference of the gaps cannot represent (3). The nonzero sum-gap
terms have not disappeared.

This operator statement alone makes no claim that every eigenspace
contains an occupied physical transition. The physical restriction
must be checked. The inherited complete spatial-parity theorem first
changes the entire basis within every momentum orbit \(\{p,-p\}\),
retaining both members and every state. Only in this complete
transfer/parity basis do the current and electric spinors of one
nonzero transition have the same gamma-zero eigenvalue. A single
generic common-momentum block is not simultaneously a parity block.
Formula (1) remains valid in its original common-momentum basis,
with all its same-transition mixed contractions; no gamma-zero
eigenspinor relation is imposed there. After the complete orbit
basis change, the two tensor
vectors in (1) have the same pair of gamma-zero eigenvalues in
each transition pair. The two same-sign cases multiply the complete
source determinant by the two opposite difference-gap factors;
the two opposite-sign cases multiply it by the two opposite
sum-gap factors in (4). The determinant is

\[
\begin{aligned}
&\|\langle r_1|T_\chi|s_1\rangle\|^2
 \operatorname{Re}\big[
 \langle r_2|T_\chi|s_2\rangle^\dagger
 \langle r_2|T_{\chi^E}|s_2\rangle\big]\\
&\qquad-
 \|\langle r_2|T_\chi|s_2\rangle\|^2
 \operatorname{Re}\big[
 \langle r_1|T_\chi|s_1\rangle^\dagger
 \langle r_1|T_{\chi^E}|s_1\rangle\big].
\end{aligned}
\tag{5}
\]

Physical parity enforces the equal gamma-zero value *within* each
current/electric pair. It imposes no equality of the two ordinary
mixed-to-current ratios between independent histories. In particular
it does not set (5) to zero for opposite gamma-zero values at equal
positive gaps. For such a pair the required sign is the sign of
(5) times its corresponding sum-gap sign. No actual value of (5)
is assigned here.

A complete history exchange reverses both (3), after interchanging
its tensor factors, and the electric antisymmetric tensor in (1).
Their contraction is unchanged: the two copies add. Moving only
the gamma-zero-weighted transfer changes the ordinary/gamma-zero
pairing and leaves (5); it is not a symmetry that discards (5).
This is a precise obstruction to this proposed *algebraic*
positivity argument, not a theorem that the physical integrated
numerator has either sign or that a signed estimate is impossible.
Equation (1) itself is the necessary-and-sufficient integrated sign
test in all common-momentum blocks. Requiring each separate term
to have one sign would be a sufficient but stronger requirement.

The polynomial direction from the inherited trial still replaces
(5) by the two full-current norms times

\[
e^{-80N^3}\big[
 (\lambda_{r_2}-\lambda_{s_2})^2
 -(\lambda_{r_1}-\lambda_{s_1})^2\big].
\]

It multiplies the same operator (3), with the original gamma-zero
weights. The two squared gaps do not become equal when the histories
are exchanged. Since
\((\lambda_r-\lambda_s)^2=4\lambda_r\lambda_s\sinh^2(E_{rs}/2)\),
ordering the energy ratios alone does not order these squares.
No relation at an unweighted numerator zero cancels this term.

## 3. A complete trial has a remainder at the original current scale

Use the already defined [full electric trial][trial], with all its
four outputs and the same original transfer:

\[
H_a=T_{\chi^E_a}+e^{-80N^3}
\big(T^2T_{\chi^E_a}-2TT_{\chi^E_a}T+T_{\chi^E_a}T^2\big).
\tag{6}
\]

The following bound also holds for its displayed opposite sign.
The double commutator preserves the complete coherent-adjoint
relation. Every power of \(T\) uses the same original mass,
coupling, density and source map. Evaluate the right side of (1)
with \(T_{\chi^E}\) replaced by this full \(H\), leaving its
current tensor, gamma-zero factors, weights and denominator intact.
The error in that trial evaluation obeys the exact bound

\[
\begin{aligned}
&\left|
\frac{P}{(Z_Nc_2)^2}
-\left.\text{right side of (1)}\right|_{T_{\chi^E}=H}
\right|\\
&\quad\le
\frac{c_2(t-2)+c_2(t+2)-2c_2(t)}{4c_2(t)}
\left[
\frac{\displaystyle\sum_a
 \left\|T^{(t-2)/2}(T_{\chi^E_a}-H_a)
                T^{(N-t-2)/2}\right\|_2^2}
 {N^3Z_Nc_2(t)}
\right]^{1/2}.
\end{aligned}
\tag{7}
\]

The norm is the full Hilbert–Schmidt norm on the original physical
Hilbert space. There is no background inverse, changed current or
reference denominator. Both thermal arcs, all Fock occupations,
all common momenta and the electric contribution at every zero of
the current matrix element remain in the norm on the right.

Here is a direct derivation of its constant. Use the complete
current probability law of equation (3) in the
[conditional-current calculation][conditional]; its notation
\(\operatorname{mean}_{c_2}\) is retained. The squared norm of the
current tensor after applying
\(\sinh E_{r_1s_1}\sinh E_{r_2s_2}\) times the middle brace of
(1), with its exact one-half product weight, is

\[
\begin{aligned}
&\operatorname{mean}_{c_2}
 [\sinh^2E_{rs}\tanh^2(tE_{rs}/2)]
 \operatorname{mean}_{c_2}[\sinh^2E_{rs}]\\
&\quad-
\left\{\operatorname{mean}_{c_2}\!\left[
 \sinh^2E_{rs}\tanh(tE_{rs}/2)
 \frac{\langle r|T_\chi|s\rangle^\dagger\gamma_0
             \langle r|T_\chi|s\rangle}
      {\|\langle r|T_\chi|s\rangle\|^2}
\right]\right\}^2\\
&\quad\le
\left\{\operatorname{mean}_{c_2}[\sinh^2E_{rs}]\right\}^2
=\left[
\frac{c_2(t-2)+c_2(t+2)-2c_2(t)}{4c_2(t)}
\right]^2.
\end{aligned}
\tag{8}
\]

The first two terms in the squared tensor operator produce the
product of means; the mixed term produces the negative square.
No gamma-zero factor is replaced by one in this identity. Its left
side is nonnegative because it is the squared norm just computed.
The inequality uses \(0\le\tanh^2(tE/2)\le1\) and subtracts
a nonnegative square. The last equality follows by adding the two
*original* thermal source weights at separations \(t-2,t+2\):
their sum minus twice the weight at \(t\) is four times the
weight at \(t\) times \(\sinh^2E_{rs}\). Equal-eigenvalue
weights obey the same identity with both sides zero.

For the second tensor, substitute \(T_{\chi^E}-H\) in the
last brace of (1). Sum its squared norm with the same one-half
product weight. Direct expansion gives its full residual norm
divided by \(N^3Z_Nc_2\), minus the squared modulus of the
complete weighted current/residual pairing. It is therefore no
larger than the displayed source norm in (7). This subtraction
is an algebraic Gram identity, not a change of source. Cauchy–Schwarz
between these two complete tensors proves (7). The neighboring
thermal trace bounds justify all sums. In particular the price in
(7) is finite at each original admitted regulator.

An independently evaluated trial value greater than the right side
of (7) would prove a positive same-mass numerator. A value less
than its negative would prove a negative numerator. Neither trial
value nor its residual norm has the required signed/current-scale
numerical or uniform bound at present. Thus (7) is a rigorous
conditional witness criterion, not an evaluated anchor. The actual
mass bracket and nonzero determinant at its possible zeros remain
separate obligations.

## 4. Fourier probes and the complete physical scope

The [pinned translation identity][translation] gives zero total
character separately in each full history. For the original source,
the sink and probe momenta are both zero; all state pairs with
\(p_r=p_s\) are retained in (1). For even periods the distinct
staggered pair has sink/probe momenta
\((\pi,\pi,\pi)\) and \(-(\pi,\pi,\pi)\). Its source mark
connects the corresponding momentum-difference blocks. The same
tensor multiplication and gamma-zero exchange act in every one
of those blocks, with the full staggered marks in both tensor
factors. The point-probe factor remains \(N^{-3}\) per history.
Neither the staggered response nor its current norm is identified
with the original one. In particular (7) is stated with the
original current only; its original normalization is not silently
copied to a different source.

For odd periods the alternating source retains its exact complete
Fourier sum with coefficient
\(8/[N^3\prod_{j=1}^3(1+e^{ip_j})]\) at each periodic momentum.
One cannot assign it the single even-period character. All those
coefficients and the changed spin structure of actual odd-period
mass reflection remain as in the pinned source. Nothing in (1)
uses odd-period staggering to identify different physical laws.

The finite Wilson-insertion sum in (2) retains the full oriented
Pfaffian polynomial on singular charts. Under even-period mass
reflection its inserted polynomial is
\((\lambda^TCW\lambda-16\Sigma)^k\); both histories keep their
entire binomial sums and all scalar/Wilson/source contacts. The
center change in the Haar formula instead preserves
\(\lambda^TCW\lambda\). These are distinct operations and no
contact is canceled by confusing them. Formula (1) follows only
after the exact full insertion sum, so it never replaces a
coincident product by separate source maps.

On the original numerator-zero set the inherited identity remains
\(\delta/W=(A+C)/G_+\). Equations (1)–(8) supply no nonzero
value for that signed mean, no admissible mass sequence and no
new completion credit. The direct Ward lane, all original
criteria and the ledger are unchanged. The accompanying verifier
checks the complete algebraic tensor identities, both thermal arcs
at even and odd periods, and the constant in (7); it evaluates no
physical spectrum or continuous Haar integral.

[spectral]: ../../b08_bv_longitudinal_20261130/spectral/complete_longitudinal_spectral_covariance.md
[moment]: ../../b08_bv_translation_20261130/moment/complete_paired_insertion_haar_moments.md
[conditional]: ../../b08_bv_conditional_20261130/conditional/complete_conditional_current_covariance.md
[translation]: ../../b08_bv_translation_20261130/translation/complete_translation_character_defect.md
[trial]: ../../b08_bv_variational_20261130/trial/complete_polynomial_trial.md
