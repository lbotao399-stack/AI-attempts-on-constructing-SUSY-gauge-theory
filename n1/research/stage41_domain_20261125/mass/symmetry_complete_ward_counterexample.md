# A full-spinor positive-transfer obstruction to a Ward-sign inference

25 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, mass agent.
Task stage41-physical-20261125,
[Issue 107](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107),
under Issue 104. Scientific input:
e381edb5441c9ff0dd4d900a9e31cf32453f075a, the frozen initial PR108
packet. This is a separate follow-up; it changes none of that packet.

**Scope.** This is an auxiliary finite positive transfer. It retains
all 64 states of six complex fermionic modes, all twelve Majorana
generators, every four-component spinor, and the full source
polynomial. It has spatial spinor covariance, parity, Majorana
conjugation and exchange, thermal reflection, positive electric–magnetic
spectral matrices, a strictly positive contact matrix, and the
canonical positive mass-order property. Those properties do not
imply a sign or nonvanishing of the original two-contraction Ward
determinant at \(t=N/3\).

The three auxiliary families below are gauge singlets: the gauge
action is the identity on the entire auxiliary Hilbert space. There
are no Wilson link variables in this example. In particular it
does not realize the original \(SU(2)\) clover construction, the
Bianchi identities, or the actual electric–magnetic operator
dynamics. It is not a counterexample to existence of the
interacting Wilson Ward root.

## 1. The unchanged Ward conventions being tested

Use the complete four-spinor contractions and current identities of
[PR75 at 437bce05fdfb2d49052d14d78b1ffa0555028145](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/437bce05fdfb2d49052d14d78b1ffa0555028145/n1/research/team_20261124/b08/README.md),
by Claude Code, claude-fable-5-2, under Li Botao; the source blob is
9212e1c3d7c4a84b014ac84a0318f58ddcfa21ba. Their actual-model
reflection and complete strip identities are proved in
[the frozen mass packet](../../stage41_physical_20261125/mass/physical_ward_reflection_and_spectrum.md).

The probe is the **full** \(\chi\), and
\[
\begin{gathered}
\chi=\chi^E+\chi^B,\qquad T_0=\gamma_0\chi^E,\qquad
S_0=\gamma_0\chi-2T_0,\\
\ell_1(\mathcal G)=\operatorname{tr}(C\mathcal G),\qquad
\ell_2(\mathcal G)=\operatorname{tr}(C\gamma_0\mathcal G),\\
c_i=\ell_i(\mathcal G^\chi),\qquad
\tau_i=\ell_i(\mathcal G^{\partial_0^cT_0}),\qquad
s_i=\ell_i(\mathcal G^{\partial_0^cS_0}),\\
\delta=c_1\tau_2-c_2\tau_1,\qquad
\widehat\delta=Z_N(m)^2\delta,\qquad
P=Z_N(m)^2(s_2\tau_1-s_1\tau_2).
\end{gathered}
\tag{1}
\]
The central difference is one half of the forward minus backward
shift. No current coefficient, trace normalization or probe in (1)
is changed between the three examples.

The labels electric and magnetic in this auxiliary construction
mean the two operator families entering these identities. They
do not assert an identification with the original field-strength
composites. That additional identification is precisely information
that a proof about the original theory may use.

## 2. The complete Fock space and its positive mass family

Take three canonical two-component spinor rows \(c^{(r)}\),
\(r=1,2,3\), with the usual unit anticommutator. The family index
labels auxiliary copies, not selected color sectors. Their full
exterior Fock space has
\[
\dim\mathcal H=2^{2+2+2}=64.
\tag{2}
\]
Both modes of every doublet and every occupation state remain.

Use the same spin frame as the physical transfer:
\[
\gamma_0=
\begin{pmatrix}I_2&0\\0&-I_2\end{pmatrix},\qquad
C=\gamma_0\gamma_2=
\begin{pmatrix}0&i\sigma_2\\i\sigma_2&0\end{pmatrix}.
\tag{3}
\]
The complete four-component Majorana spinor for each doublet is
\[
\lambda^{(r)}=
\begin{pmatrix}
-i\sigma_2(c^{(r)\dagger})^T\\
c^{(r)}
\end{pmatrix}.
\tag{4}
\]
This specifies the relative creation-row phase. Direct
anticommutation gives, on the full Hilbert space,
\[
\begin{gathered}
\lambda^{(r)\dagger}=\lambda^{(r)T}C\gamma_0,\\
\{\lambda^{(r)}_\alpha,\lambda^{(s)\dagger}_\beta\}
 =\delta_{rs}\delta_{\alpha\beta}I_{\mathcal H},\qquad
\{\lambda^{(r)}_\alpha,\lambda^{(s)}_\beta\}
 =\delta_{rs}(C\gamma_0)_{\alpha\beta}I_{\mathcal H}.
\end{gathered}
\tag{5}
\]
All twelve source coordinates are retained. The declared ordered
source polynomial has the full, oriented thermal products of these
operators as its coefficients. At coincident time the order in
(4), followed by the family order, fixes their orientation;
anticommutation fixes every other order and its contact. The
thermal state below is quadratic,
so its complete even products are the full signed pairing sum of
its two-point functions, and its odd products vanish. This
specifies the whole source polynomial, including saturation
coefficients. No subset of pairings is selected.

An arbitrary finite set of time-labelled sources has an independent
Grassmann tag for every chosen time, family and spinor coordinate.
The same operator at two distinct times therefore has two distinct
tags. Every ordered product, every CAR contact and every Wick
contraction for that entire labelled set is retained. With all
twelve tags at each of the \(N\) slices, the external algebra has
\(12N\) generators and can have degree \(12N\). The complete
twelve-tag coincident polynomial is only the finite subcase
enumerated by the verifier; it is not a truncation of the
multi-time hierarchy.

On the six-dimensional one-particle space let the existing
canonical middle matrix and transfer be
\[
\begin{aligned}
B_m&=\operatorname{diag}\big((2+m)I_2,(4+m)I_2,(2+m)I_2\big),\\
T_m&=\frac{\det B_m}{256}\,\Gamma(B_m^{-1}),\qquad m>-1.
\end{aligned}
\tag{6}
\]
Here \(\Gamma\) is the full exterior action used in the canonical
transfer construction: it acts on every exterior degree. The
factor 256 is \(\det B_0\). Equation (6) is the same hole-product
form as that canonical middle factor, with
\[
B_m=(1+m)I_6+\operatorname{diag}(I_2,3I_2,I_2),\qquad
0\le\operatorname{diag}(I_2,3I_2,I_2)\le6I_6.
\tag{7}
\]
Equation (7) is a comparison of the stated matrix form and bounds.
It is not a claim that this diagonal matrix is the original
spatial Wilson operator.

On an occupation state with \(n_r=0,1,2\) particles in doublet
\(r\), every eigenvalue is exactly
\[
\frac1{256}(2+m)^{4-n_1-n_3}(4+m)^{2-n_2}>0.
\tag{8}
\]
Its logarithmic mass derivative is
\[
\frac{4-n_1-n_3}{2+m}+\frac{2-n_2}{4+m}.
\]
There are six possible holes, so this proves on the entire space
\[
0\le T_m'\le\frac6{1+m}\,T_m,\qquad m>-1.
\tag{9}
\]
The transfer is a polynomial in the mass. Its exact thermal
partition function, with no state omitted, is
\[
Z_N(m)=
\frac{\big[1+(2+m)^N\big]^4\big[1+(4+m)^N\big]^2}{256^N}.
\tag{10}
\]
At zero mass the three one-particle transfer ratios are
\(1/2,1/4,1/2\), each with its two spin states, and
\[
Z_N(0)=(1+2^{-N})^4(1+4^{-N})^2>0.
\tag{11}
\]

## 3. Spinor covariance, parity and complete thermal reflection

For a proper spatial spin rotation \(u\in SU(2)\), the unitary
exterior action of \(u^\dagger\) in each doublet implements
\[
\lambda^{(r)}\longmapsto
\begin{pmatrix}u&0\\0&u\end{pmatrix}\lambda^{(r)}.
\tag{12}
\]
Indeed \(i\sigma_2u^*=u\,i\sigma_2\). The transfer in (6) commutes
with this unitary because its two spin entries in each doublet
are equal. Equation (12) therefore supplies all proper spatial
rotations, and in particular the cubic subgroup of the original
regulator.

The unitary phase \(i^{\,n_1+n_2+n_3}\) implements the full
Majorana spatial parity matrix \(i\gamma_0\). Its square is
fermion parity. It commutes with \(T_m\), and
\[
(i\gamma_0)^TC(i\gamma_0)=C.
\tag{13}
\]
The adjoint relation in (5) is the full Majorana conjugation
relation in this frame. It is not an assumption of a separate
particle-hole unitary commuting with the Hamiltonian.

The two-point functions can be calculated before any spinor
contraction. For \(r=1,3\), the full normalized spinor matrix is
\[
\frac{\operatorname{Tr}_{\mathcal H}
 [T_m^{N-t}\lambda^{(r)}_\alpha T_m^t\lambda^{(r)}_\beta]}
 {Z_N(m)}
=\left[
\frac1{1+(2+m)^N}
\begin{pmatrix}
0&-(2+m)^t i\sigma_2\\
(2+m)^{N-t}i\sigma_2&0
\end{pmatrix}
\right]_{\alpha\beta}.
\tag{14}
\]
For \(r=2\), the same full matrix is
\[
\left[
\frac1{1+(4+m)^N}
\begin{pmatrix}
0&-(4+m)^t i\sigma_2\\
(4+m)^{N-t}i\sigma_2&0
\end{pmatrix}
\right]_{\alpha\beta}.
\tag{15}
\]
Different-family matrices vanish by the exact Fock trace. The
other doublets' partition factors cancel algebraically in
(14)–(15); those states and their source coefficients remain
in (2), (5) and (10).

For any of the real linear combinations used below, equations
(14)–(15) imply the Majorana exchange relation
\[
\mathcal G^{A,B}(t)=\mathcal G^{B,A}(N-t)^T.
\tag{16}
\]
Here \(A,B\) denote only the two full source arguments of this
display, not additional physical fields. The minus sign of
fermionic time ordering on negative times gives the original
antiperiodic extension. In particular
\[
\mathcal G^{\lambda^{(r)},\lambda^{(r)}}(0^+)
+\mathcal G^{\lambda^{(r)},\lambda^{(r)}}(N^-)
=C\gamma_0.
\tag{17}
\]
Thus the endpoint jump is exactly the contact in (5).

The same time-reflection matrix as in the actual Wilson proof is
\(i\gamma_0\gamma_5\). Equations (14)–(15) give
\[
\begin{gathered}
(i\gamma_0\gamma_5)^TC(i\gamma_0\gamma_5)=C,\\
\mathcal G^{A,B}(t)=
-(i\gamma_0\gamma_5)\mathcal G^{A,B}(N-t)
                    (i\gamma_0\gamma_5)^T.
\end{gathered}
\tag{18}
\]
At coincident time reflection reverses the declared order with
its graded fermionic sign. This preserves (5) because
\[
(i\gamma_0\gamma_5)(C\gamma_0)(i\gamma_0\gamma_5)^T
=-C\gamma_0.
\]
The contact has not been set to zero. These are the auxiliary
ordered contacts; they are not asserted to be the original
joint coherent clover contacts. Equation (18) gives precisely
the odd \(\ell_1\) and even \(\ell_2\) thermal parities used in
the physical packet. At coincidence the ordered relation is
\[
\mathcal G^{A,B}(0^+)=
-(i\gamma_0\gamma_5)
  \mathcal G^{B,A}(0^+)^T
  (i\gamma_0\gamma_5)^T.
\]
Restoring the declared canonical order in this relation retains
the CAR contact (17); it is not a contact-free exterior
substitution. The full pairing identity and (17) extend
the covariance to every ordered source coefficient, including
coincidences. The checked symmetries require no restriction of a
spinor entry or an occupation state.

## 4. Three full electric–magnetic source families

In every case set
\[
\chi=\lambda^{(1)}+\lambda^{(2)}+\lambda^{(3)}.
\tag{19}
\]
The three examples are the following exact choices:

| Case | \(\chi^E\) | \(\chi^B\) |
|---|---|---|
| First | \(\frac13(\lambda^{(1)}+\lambda^{(3)})+\frac1{15}\lambda^{(2)}\) | \(\frac23(\lambda^{(1)}+\lambda^{(3)})+\frac{14}{15}\lambda^{(2)}\) |
| Second | \(\frac13(\lambda^{(1)}+\lambda^{(3)})+\frac2{15}\lambda^{(2)}\) | \(\frac23(\lambda^{(1)}+\lambda^{(3)})+\frac{13}{15}\lambda^{(2)}\) |
| Third | \(\frac13(\lambda^{(1)}+\lambda^{(3)})+\frac15\lambda^{(2)}\) | \(\frac23(\lambda^{(1)}+\lambda^{(3)})+\frac45\lambda^{(2)}\) |

All coefficients are nonzero. The full \(\chi\) is the same in
the three cases. Every electric and magnetic family transforms
as the full spinor under (12)–(18). The resulting \(T_0\) and
\(S_0\) are exactly (1); all three family coefficients in \(S_0\)
are also nonzero.

The full electric–magnetic anticommutator matrix, with each entry
multiplied by \(I_4\) on the original spinor and by
\(I_{\mathcal H}\), is respectively
\[
\begin{pmatrix}
17/75&38/75\\38/75&44/25
\end{pmatrix},\qquad
\begin{pmatrix}
6/25&14/25\\14/25&41/25
\end{pmatrix},\qquad
\begin{pmatrix}
59/225&136/225\\136/225&344/225
\end{pmatrix}.
\tag{20}
\]
Their determinants are, respectively,
\[
\frac{32}{225},\qquad \frac2{25},\qquad\frac8{225}.
\tag{21}
\]
Their diagonal entries are positive. Thus the entire two-family
contact matrix is strictly positive in every case. In particular
there is no operator-family linear dependence that could explain
the vanishing determinant obtained below.

The spectral family matrices have an even stronger entrywise
positivity property. The two doublets with one-particle
parameter \(2+m\) supply
\[
2
\begin{pmatrix}1/3\\2/3\end{pmatrix}
\begin{pmatrix}1/3&2/3\end{pmatrix},
\tag{22}
\]
and the remaining doublet supplies, in the three cases,
\[
\begin{pmatrix}1/15\\14/15\end{pmatrix}
\begin{pmatrix}1/15&14/15\end{pmatrix},\qquad
\begin{pmatrix}2/15\\13/15\end{pmatrix}
\begin{pmatrix}2/15&13/15\end{pmatrix},\qquad
\begin{pmatrix}1/5\\4/5\end{pmatrix}
\begin{pmatrix}1/5&4/5\end{pmatrix}.
\tag{23}
\]
All these matrices are positive semidefinite, and every entry,
including the mixed entries, is positive. Multiplication of
(14) or (15) on the right by \(C\gamma_0\) gives a positive
diagonal spinor matrix. Therefore every complete transition
contribution to the corresponding electric–magnetic adjoint
spectral matrix is positive semidefinite. Reversal of the
transition has its original positive thermal weight. All
degenerate occupation states are included in this assertion.

## 5. Complete two-step strips and the original six amplitudes

Define the marked two-step transfer of any of these sources
by \(T_O=T_m O T_m\). This is a complete two-step mark, with
both ordinary transfers included. Its literal separated trace is
\[
\begin{aligned}
\mathcal G^{A,B}_{\alpha\beta}(t)
&=\frac1{Z_N(m)}\operatorname{Tr}_{\mathcal H}
 [T_m^{N-t-2}T_{A_\alpha}T_m^{t-2}T_{B_\beta}]\\
&=\frac1{Z_N(m)}\operatorname{Tr}_{\mathcal H}
 [T_m^{N-t}A_\alpha T_m^tB_\beta].
\end{aligned}
\tag{24}
\]
Thus its total temporal length and both offsets agree with the
complete strip convention in the physical packet. The original
central difference is
\[
\frac1{2Z_N(m)}\operatorname{Tr}_{\mathcal H}
 [T_m^{N-t-3}[T_{A_\alpha},T_m^2]
                      T_m^{t-3}T_{B_\beta}].
\tag{25}
\]
All coincident products use (5) and the complete joint operator
product. They are not inferred by factorizing marks at a shared
boundary.

Take exactly \(N=12\), \(t=N/3=4\), \(m=0\), including times
three and five in every central difference. Equations (14)–(15)
give in all three cases
\[
(c_1,c_2)=
\frac1{68736258049}
\big(-16641032640,\ 18792711744\big).
\tag{26}
\]
The following entries are the complete numerators over the same
denominator \(68736258049\):

| Case | \(\tau_1\) | \(\tau_2\) | \(s_1\) | \(s_2\) |
|---|---:|---:|---:|---:|
| First | \(-4093395120\) | \(4630790480\) | \(-4895751600\) | \(5439439952\) |
| Second | \(-4160258160\) | \(4698177936\) | \(-4762025520\) | \(5304665040\) |
| Third | \(-4227121200\) | \(4765565392\) | \(-4628299440\) | \(5169890128\) |

Taking exactly the two determinants in (1) yields
\[
\begin{array}{c|cc}
&\delta&P/Z_{12}(0)^2\\ \hline
\text{First}&-1966080/68736258049&5898240/68736258049\\
\text{Second}&0&4423680/68736258049\\
\text{Third}&1966080/68736258049&2949120/68736258049 .
\end{array}
\tag{27}
\]
All unnormalized factors are retained. In particular the second
case has
\[
\widehat\delta=0,\qquad
P=\frac{4423680}{68736258049}
       (1+2^{-12})^8(1+4^{-12})^4>0.
\tag{28}
\]
The original Ward condition is singular here. Equation (28) is
not a zero of its numerator.

## 6. The exact reason for the singular determinant

At zero mass the forward-minus-backward evolution of the two
full source spinors in (14)–(15) multiplies their creation and
annihilation rows by opposite factors. Equivalently, on the
complete Fock space,
\[
\begin{aligned}
\left.\frac{T_m^{-1}\lambda^{(r)}T_m
       -T_m\lambda^{(r)}T_m^{-1}}2\right|_{m=0}
 &=\frac{2-1/2}{2}\gamma_0\lambda^{(r)}
   =\frac34\gamma_0\lambda^{(r)},\quad r=1,3,\\
\left.\frac{T_m^{-1}\lambda^{(2)}T_m
       -T_m\lambda^{(2)}T_m^{-1}}2\right|_{m=0}
 &=\frac{4-1/4}{2}\gamma_0\lambda^{(2)}
   =\frac{15}{8}\gamma_0\lambda^{(2)}.
\end{aligned}
\tag{29}
\]
Thus in the second case the two energy-weighted coefficients
coincide exactly:
\[
\frac13\frac34=\frac2{15}\frac{15}{8}=\frac14
\quad\Longrightarrow\quad
\partial_0^c\chi^E=\frac14\gamma_0\chi,\qquad
\partial_0^cT_0=\frac14\chi
\quad\text{in the second case at }m=0.
\tag{30}
\]
Here \(T_0\) is the original current of (1). Consequently
\(\tau_1=c_1/4\) and \(\tau_2=c_2/4\) as operator-induced
identities, at every separated time. The two source families
are independent by (21), but their energy-weighted contractions
in the Ward determinant are aligned. A positive contact matrix
does not exclude that alignment.

## 7. Positive mass order does not remove the obstruction

Keep the second case's coefficients fixed as \(m\) varies.
The exact energy-weight difference is
\[
\begin{aligned}
&\frac2{15}\frac{(4+m)-(4+m)^{-1}}2
 -\frac13\frac{(2+m)-(2+m)^{-1}}2\\
&\hspace{1cm}
=-\frac{m(m+3)(3m+11)}{30(m+2)(m+4)}.
\end{aligned}
\tag{31}
\]
For the same \(N=12\), \(t=4\), the complete determinant is
\[
\begin{aligned}
\delta(m)
={}&-\frac{8m(m+3)(3m+11)}{15(m+2)(m+4)}\\
&\times
\frac{(2+m)^4(4+m)^8-(2+m)^8(4+m)^4}
 {[1+(2+m)^{12}][1+(4+m)^{12}]}.
\end{aligned}
\tag{32}
\]
The second factor is strictly positive for every \(m>-1\).
Thus \(\delta(m)\) is positive for \(-1<m<0\), zero at zero,
and negative for \(m>0\), although the exact positive mass
order (9) holds throughout.

The complete numerator is simultaneously
\[
\begin{aligned}
\frac{P(m)}{Z_{12}(m)^2}
={}&\frac45\big[(2+m)-(2+m)^{-1}\big]
             \big[(4+m)-(4+m)^{-1}\big]\\
&\times
\frac{(2+m)^4(4+m)^8-(2+m)^8(4+m)^4}
 {[1+(2+m)^{12}][1+(4+m)^{12}]}>0 .
\end{aligned}
\tag{33}
\]
In particular
\[
\delta'(0)=-\frac{2162688}{68736258049}\ne0.
\tag{34}
\]
This derivative includes the complete derivative of the thermal
normalization and of both intervening transfer powers. In the
two-step convention it equally includes both mass derivatives
inside each marked strip.

Away from zero the exact original quotient in this auxiliary
family is
\[
\frac{P(m)}{\widehat\delta(m)}
=-\frac{3(m+1)(m+3)(m+5)}{2m(3m+11)},\qquad
m>-1,\quad m\ne0.
\tag{35}
\]
It has no zero in that interval and is undefined at zero.
Equations (32)–(35) are properties of this auxiliary model,
not conclusions about a physical Wilson mass trajectory.

The obstruction is not confined to period twelve. For every
\(3\mid N\), \(N\ge12\), take the original \(t=N/3\).
Equations (32) and (33) hold with powers \(4,8,12\) replaced
by \(N/3,2N/3,N\), respectively, and with \(Z_N(m)\).
Their common positive factor is then exactly
\[
\frac{(2+m)^{N/3}(4+m)^{2N/3}
       -(2+m)^{2N/3}(4+m)^{N/3}}
 {[1+(2+m)^N][1+(4+m)^N]}>0,\qquad m>-1.
\tag{36}
\]
Thus the quotient (35) is unchanged, and the singular
denominator at zero mass persists for every such period.

## 8. The precise physical information still needed

This construction preserves both spectral Gram positivity and
strict electric–magnetic contact positivity. The failure in
(30) concerns the **energy-weighted** mixed source entering
the central-difference current. Consequently a sign or
nonvanishing theorem for the original determinant must use
more than those positivity and symmetry properties. The
actual \(SU(2)\) clover operator, the electric versus magnetic
equations and their complete contacts, or an interacting
spectral transversality estimate could supply that additional
information. None is disproved here.

The full original probe and its two trace contractions remain
the correct problem. No midpoint replacement, electric-only
probe, selected spinor sector or loss of source coefficients
is used in the inference test. No B08 completion or score
change follows from this example.

## 9. Exact replay boundary

The verifier is
[verify_symmetry_complete_ward.py](verify_symmetry_complete_ward.py),
with deterministic output
[symmetry_complete_ward_certificate.json](symmetry_complete_ward_certificate.json).
It uses rational arithmetic on the entire 64-state Fock space.
It checks all twelve-generator anticommutators, the full
spinor rotation algebra, parity matrix entries, conjugation
and reflection, complete contact jumps, two-step offsets,
both determinants, the full normalized mass derivative,
and every one of the 4096 coincident-source coefficients at
five mass values. It also checks the original separation at
periods twelve, fifteen, eighteen and twenty-four, at three
signed masses within the original small mass interval.

The finite checks certify exactly this finite construction.
They do not evaluate an interacting Wilson integral or
establish its spectral sign. The separate analytic argument
above proves the all-source covariance, positive mass order
and interval statements. In particular, the 4096-coefficient
enumeration is the entire twelve-tag coincident audit at each
declared mass. The full multi-time hierarchy retains arbitrary
finite labelled sets and all their Wick contractions; its
covariance is proved analytically, rather than being inferred
from a degree-twelve cutoff.

Replay command:

    python3 -I -B n1/research/stage41_domain_20261125/mass/verify_symmetry_complete_ward.py --check
