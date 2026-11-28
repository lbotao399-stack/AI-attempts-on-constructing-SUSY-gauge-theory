# Positive bare-mass accretivity and the missing original Ward sign

Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
`/root/tuning_sign`. 27 November 2026, America/Los_Angeles.
Original Wilson–Majorana B08.3, Issue 149, task `cliff40-15`, PR 166.
Exact input: `47c86c54fef029f2fd68d024d02c39a605bd7459`.

**Scope.** The positive bare-mass inverse bound below is an exact
original-model identity. It does not give the sign of the original Ward
numerator. A complete auxiliary thermal calculation then shows that
strict full-current and electric/magnetic Gram positivity, positive
mixed pairings, the original linear current algebra and even zero mixing
do not supply that sign. The auxiliary calculation is not a Wilson gauge
integral or an original clover construction. No actual tuned mass, new
score, or no-go result for Wilson tuning is asserted.

The pinned original action and the earlier complete 64-state thermal
construction are listed in [source_registry.json](source_registry.json).
The earlier construction established determinant-sign obstructions; the
new calculation isolates the Ward-numerator sign with exactly zero mixing
and masses exactly at the two original cap endpoints.

## 1. What positive bare mass proves on every original gauge field

The original adjoint shifts `T_mu` include the antiperiodic temporal
seam. They are unitary and commute with the constant Clifford matrices.
The displayed original Wilson matrix therefore gives exactly

\[
\frac{D_W(m)+D_W(m)^\dagger}{2}
=mI+\frac12\sum_{\mu=0}^3(T_\mu-I)^\dagger(T_\mu-I).
\tag{1}
\]

For every complete spinor field and every \(m>0\), its quadratic form
is at least \(m\) times the squared norm. Cauchy–Schwarz then gives the
smallest-singular-value and inverse bounds

\[
\|D_W(m)\lambda\|\ge m\|\lambda\|,
\qquad
\|D_W(m)^{-1}\|\le\frac1m.
\tag{2}
\]

No gauge-field smoothness, physical gap, spinor omission or change of
thermal signs is used. In particular, at the original positive endpoint,

\[
m=\frac1{2592}
\quad\Longrightarrow\quad
\|D_W(m)^{-1}\|\le2592.
\tag{3}
\]

This controls absolute fermionic insertions. It is not an oriented
inequality for

\[
P=\widehat s_2\widehat\tau_1-
  \widehat s_1\widehat\tau_2.
\tag{4}
\]

The two factors of each product in (4) are separately integrated mixed
current amplitudes. The exact original divergence identity also retains
the gauge-force, lattice product-rule, Bianchi and Wilson terms. In
particular the Wilson contribution is the complete insertion
`gamma(F^a)(W lambda)^a`, accompanied by all the other original remainder
terms; it is not the nonnegative quadratic form `lambda^dagger W lambda`.
Neither taking the Hermitian part of `D_W` nor gamma-five Hermiticity
turns (4) into a positive expression. This research pass obtained no
uniform original sign estimate at either cap endpoint.

## 2. Complete auxiliary thermal sources

Use exactly the earlier auxiliary six-complex-mode Fock space, with all
\(2^6=64\) states, two modes in each of three colors, and all four
positions of each canonical Majorana spinor column. The positive transfer
and its complete thermal partition are

\[
T=2^{-\sum_{j=1}^{4}c_j^\dagger c_j}
  3^{-\sum_{j=5}^{6}c_j^\dagger c_j},
\qquad
Z_N=(1+2^{-N})^4(1+3^{-N})^2.
\tag{5}
\]

The full marked column is unchanged:

\[
T_\chi=T(\lambda^1+\lambda^2+\lambda^3)T.
\tag{6}
\]

Choose either the upper signs throughout or the lower signs throughout:

\[
\begin{aligned}
T_{\chi^E}
&=T\left[
\left(\frac12\mathbin{\pm}\frac1{3888}\right)
 (\lambda^1+\lambda^2)
+\left(\frac12\mathbin{\pm}\frac1{6912}\right)\lambda^3
\right]T,\\
T_{\chi^B}
&=T\left[
\left(\frac12\mathbin{\mp}\frac1{3888}\right)
 (\lambda^1+\lambda^2)
+\left(\frac12\mathbin{\mp}\frac1{6912}\right)\lambda^3
\right]T.
\end{aligned}
\tag{7}
\]

Every coefficient of both complete pieces is strictly between zero and
one. Both pieces occur in every color; all creation and annihilation
rows and their charge-conjugation signs remain. Their sum is (6).
The complete auxiliary `T_0` and `S_0` marks are exactly

\[
T_{T_0}=\gamma_0T_{\chi^E},\qquad
T_{S_0}=\gamma_0T_\chi-2T_{T_0}.
\tag{8}
\]

All marks retain the two outer transfer factors. The coherent adjoint,
full thermal trace and original readout convention are exactly those of
the pinned construction. The factor \(1/N^3\) below is its common
positive normalization; these 64 states are not claimed to constitute
the original \(N^4\) Wilson lattice.

## 3. Both thermal images and the exact numerator sign

For \(3\mid N\), \(N\ge36\), and \(t=N/3\), the complete trace gives

\[
\begin{aligned}
c_1(t)&=\frac1{N^3}\left[
\frac{4(2^{-(N-t)}-2^{-t})}{1+2^{-N}}
+\frac{2(3^{-(N-t)}-3^{-t})}{1+3^{-N}}\right],\\
c_2(t)&=\frac1{N^3}\left[
\frac{4(2^{-(N-t)}+2^{-t})}{1+2^{-N}}
+\frac{2(3^{-(N-t)}+3^{-t})}{1+3^{-N}}\right].
\end{aligned}
\tag{9}
\]

Thus \(c_2>|c_1|\). Use the already defined folded coefficients of
the pinned construction,

\[
E_1=\log2,\quad E_2=\log3,\quad h=N/2-t,
\]

\[
b_1=\frac{8\,2^{-N/2}}{N^3(1+2^{-N})},\qquad
b_2=\frac{4\,3^{-N/2}}{N^3(1+3^{-N})},\qquad
a_1=-b_1,\quad a_2=-b_2.
\tag{10}
\]

The symbols \(b_1,b_2\) in (10) are folded coefficients only; they
are distinct from the original defect readouts used in section 5.
The centered difference has the exact factors

\[
\sinh(\log2)=\frac34,\qquad
\sinh(\log3)=\frac43,\qquad
\sinh(\log2)\sinh(\log3)=1.
\tag{11}
\]

The complete Wronskian is therefore

\[
c_1\partial_0^cc_1-c_2\partial_0^cc_2
=\frac7{12}b_1b_2\sinh[h\log(3/2)]>0.
\tag{12}
\]

The electric weights in (7) multiply the corresponding complete mixed
folded coefficients. Substituting them into both original readouts and
retaining the centered difference gives

\[
\begin{aligned}
c_1\tau_2-c_2\tau_1
={}&b_1b_2\sinh[h\log(3/2)]\\
&\times\left[
\frac43\left(\frac12\mathbin{\pm}\frac1{6912}\right)
-\frac34\left(\frac12\mathbin{\pm}\frac1{3888}\right)
\right]\\
={}&\frac7{24}b_1b_2\sinh[h\log(3/2)]>0.
\end{aligned}
\tag{13}
\]

The signed part cancels because
\((4/3)/6912=(3/4)/3888=1/5184\).
For the normalized original numerator the full current identity gives

\[
\begin{aligned}
s_2\tau_1-s_1\tau_2
&=(\partial_0^cc_1)\tau_1-(\partial_0^cc_2)\tau_2\\
&=b_1b_2\sinh[h\log(3/2)]
\left[
\left(\frac12\mathbin{\pm}\frac1{3888}\right)
-\left(\frac12\mathbin{\pm}\frac1{6912}\right)
\right]\\
&=\mathbin{\pm}\frac7{62208}
 b_1b_2\sinh[h\log(3/2)].
\end{aligned}
\tag{14}
\]

The coefficient is exact: \(1/3888-1/6912=7/62208\).
The unchanged original quotient definitions are

\[
\mathfrak m=\frac{s_2\tau_1-s_1\tau_2}{c_1\tau_2-c_2\tau_1},
\qquad
A=\frac{s_1c_2-s_2c_1}{c_1\tau_2-c_2\tau_1}.
\]

Combining (12)–(14) proves, on both complete auxiliary families,

\[
\boxed{
\delta=\frac12(c_1\partial_0^cc_1-c_2\partial_0^cc_2)>0,
\qquad A=0,
\qquad\mathfrak m=\mathbin{\pm}\frac1{2592}.}
\tag{15}
\]

No suppressed thermal image or continuum time derivative is used.
The positive original denominator is identical in the two families,
while the original numerator changes sign.

## 4. Strict complete electric/magnetic Gram

The positive thermal form of the earlier construction contracts every
four-spinor position. Its matrix on the two full current pieces has
strictly positive diagonal and off-diagonal entries, because every
weight in (7) and every thermal weight in (9) is positive. Direct
expansion of its determinant gives exactly

\[
\boxed{
\det\operatorname{Gram}_t(\chi^E,\chi^B)
=b_1b_2\cosh(h\log2)\cosh(h\log3)
\left(\frac7{62208}\right)^2>0.}
\tag{16}
\]

The equality follows by multiplying both diagonal pairings and
subtracting the square of their full mutual pairing; the same-frequency
terms cancel, while the two cross-frequency terms leave the squared
difference of the electric weights. This is not an inferred positivity
of a mixed current. It is the exact complete thermal Gram calculation.
Thus neither strict Gram positivity nor a restriction to bounded or even
zero mixing removes the numerator-sign ambiguity in (15).

## 5. The signed defect and the limitation of this example

For an auxiliary bare mass fixed at the original positive cap value
\(m=1/2592\), define the entire auxiliary defect mark by
\(-\partial_0^c S_0-m\chi\), with the original centered source placements.
Its two readouts obey the exact linear Ward relations. Here `b_i` again
means those defect readouts, not (10). Equation (15) gives

\[
s_i=-\mathfrak m c_i,
\qquad b_i=(\mathfrak m-m)c_i
=\begin{cases}
0,&\text{upper-sign family},\\
-\dfrac2{2592}c_i,&\text{lower-sign family}.
\end{cases}
\tag{17}
\]

In both cases the complete signed transverse defect vanishes:

\[
c_1b_2-c_2b_1=0.
\tag{18}
\]

This exact cancellation emphasizes the missing information: controlling
the transverse defect and mixing does not determine the longitudinal
additive mass shift. The auxiliary defect is not asserted to equal the
original Wilson cubic defect polynomial. The auxiliary source columns
are not asserted to be the actual clover currents on any Wilson gauge
field. Therefore (15)–(18) do not assert a negative Ward mass in the
actual positive-bare-mass Wilson law. They rigorously exclude only an
inference from the enumerated thermal/algebraic premises alone.

## 6. Verification and the actual missing estimate

The adjacent exact verifier imports the pinned full-state trace routines
and separately constructs every canonical mode, spinor row and source
coefficient in (5)–(8). It evaluates all 64 states at `N=36` and `N=39`,
with both signs, and compares the direct matrix traces with (9),
(12)–(18). Source hashes are checked separately. No original physical
compact integral is evaluated. The four physical-spinor positions and
both thermal orientations are never replaced by a selected channel.

The missing actual endpoint estimate remains a signed bound for the
complete independently integrated Wilson numerator, or an equivalent
direct residual witness, on the prescribed coupling family. The
positive-mass bound (3) alone supplies neither. A uniform massive-fermion
weak-coupling comparison with every gauge remainder and original
normalization retained would be a possible additional supplier; this
packet does not claim that comparison or an actual tuned sequence.
