# Strict complete thermal forms do not exclude the mixed electric origin

29 November 2026, America/New_York. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/signed_acceptance`.
Input PR #233: `b3f27a4533d10ea48fdd60f83cb96bc6f76c6a4b`, tree
`7938aede45f4573d44e70b93839ba2247a109e24`.

This note investigates the original integrated electric pair. Its new
negative control is a complete canonical thermal calculation: both
mixed responses vanish although every nonzero real electric/magnetic
combination has a strict derivative selfresponse and a strict
self-Wronskian. Even the full equal-time mixed canonical
anticommutation matrix is strictly positive. Thus those structural
properties alone do not exclude the origin. The control is not a
Wilson gauge field or an evaluation of an original physical center.

Section 1 identifies the still-needed comparison using the original
complete electric and magnetic sources. Sections 2–5 calculate the
distinct auxiliary obstruction. No physical numerator endpoint,
determinant margin, or original admissible small-ratio sequence is
established. Completion credit is zero; the reviewed score stays
`1011/25 = 40.44`.

## 1. The exact original comparison on a possible numerator zero

Keep the original domain

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad |m|\le1/2592,
\qquad\beta_N=4\log N,\qquad J=\lceil64\log N\rceil-2.
\tag{1}
\]

The complete physical thermal form and its centered difference have
their meanings in the [original derivative-Gram theorem][gram]. In
particular, the two currents in that theorem are the actual two
terms of `chi = chi^E + chi^B`, including all clover leaves and
canonical source/density derivatives. The partition is independent
of the separation when taking its centered difference. Its exact
identity is

\[
2\tau_1=
-\partial_0^c\langle\chi^B,\chi^B\rangle_t
+\partial_0^c\langle\chi^E,\chi^E\rangle_t
+\partial_0^c c_2(t).
\tag{2}
\]

The original [common-zero identities][zero], without assuming a
nonzero determinant, imply on the possible-zero set `P = 0`

\[
\boxed{\begin{aligned}
\frac{\delta}
{c_1\partial_0^c c_1-c_2\partial_0^c c_2}
&=\frac{\tau_1}{\partial_0^c c_2}\\
&=\frac12\left[
1+
\frac{-\partial_0^c\langle\chi^E,\chi^E\rangle_t
      +\partial_0^c\langle\chi^B,\chi^B\rangle_t}
     {-\partial_0^c c_2(t)}\right].
\end{aligned}}
\tag{3}
\]

Both divisions are valid on the whole original mass cap: the full
current has strictly positive Wronskian and strictly negative
centered selfresponse. Equation (3) uses the first inverse identity
of the common-zero theorem and (2). It does not divide by `delta`.
The two products defining `P` and the Wronskian retain independent
complete physical histories.

For example, the concrete actual-source estimate

\[
-\partial_0^c\langle\chi^B,\chi^B\rangle_t
+\partial_0^c\langle\chi^E,\chi^E\rangle_t
\le-\tfrac12\partial_0^c c_2(t)
\qquad\text{on the possible-zero set }P=0
\tag{4}
\]

would give the physical signed margin

\[
\delta\ge\tfrac14
\bigl(c_1\partial_0^c c_1-c_2\partial_0^c c_2\bigr)>0.
\tag{5}
\]

The identical unnormalized statement multiplies both sides of (5)
by `Z_N^2`, and uses `widehat delta` and the two original hatted
current amplitudes. Thus no new partition lower bound or substitute
current divisor is introduced. Equation (4) is a still-missing
physical estimate, not an additional acceptance condition and not
a result of this packet. The weaker nonvanishing required by the
original common-zero criterion remains sufficient.

At a simultaneous electric zero, the already accepted derivative
Gram instead gives

\[
-\partial_0^c\langle\chi^B,\chi^B\rangle_t
=-\partial_0^c\langle\chi^E,\chi^E\rangle_t
 -\partial_0^c c_2(t),
\tag{6}
\]

and its strictly positive determinant becomes

\[
\bigl[-\partial_0^c\langle\chi^E,\chi^E\rangle_t\bigr]
\bigl[-\partial_0^c c_2(t)\bigr]>0.
\tag{7}
\]

The additional second readout contains the original `gamma_0` and
the other hyperbolic factor. The following control retains that
second condition, the complete canonical algebra, and strict
self-Wronskians for every real source combination. It shows why
these facts still do not establish (4) or exclude equality (6).

## 2. The complete canonical thermal control

This section concerns the complete six-complex-mode Fock space,
of dimension 64, used in the inherited [two-time control][two-time]
and [electric-Wronskian control][electric]. It is not identified
with the original Wilson Hilbert space. Each of the three colors
retains its two canonical modes and its entire four-spinor Majorana
column. The canonical annihilation operators are the existing
`c_j`, `j = 1,...,6`; their anticommutation relations are exact on
all 64 states. The complete color columns `lambda^1,lambda^2,lambda^3`
use the fixed coherent-adjoint convention of those sources. No
spinor position or canonical occupation state is omitted.

Use the strictly positive auxiliary transfer and its entire partition

\[
\begin{aligned}
T&=2^{-(c_1^\dagger c_1+c_2^\dagger c_2)}
   3^{-(c_3^\dagger c_3+c_4^\dagger c_4)}
   5^{-(c_5^\dagger c_5+c_6^\dagger c_6)},\\
Z_N&=(1+2^{-N})^2(1+3^{-N})^2(1+5^{-N})^2.
\end{aligned}
\tag{8}
\]

The subscripts on the canonical operators in (8) are the six mode
labels, not the original scalar readouts. The latter will again
carry a separation argument below.

For every admitted `N = 3t`, retain the following entire marked
columns, with the displayed two transfer factors in each mark:

\[
T_\chi=T(\lambda^1+\lambda^2+\lambda^3)T,
\tag{9}
\]

\[
\boxed{\begin{aligned}
T_{\chi^E}=T\Bigg[&
\frac{16}{9}\left(\frac23\right)^t
\frac{1+2^{-N}}{1+3^{-N}}
\frac{3^{-t}-5^{-t}}{2^{-t}-5^{-t}}\lambda^1
-\lambda^2\\
&+\frac59\left(\frac53\right)^t
\frac{1+5^{-N}}{1+3^{-N}}
\frac{2^{-t}-3^{-t}}{2^{-t}-5^{-t}}\lambda^3
\Bigg]T,
\end{aligned}}
\tag{10}
\]

\[
\begin{aligned}
T_{\chi^B}=T\Bigg[&
\left(1-\frac{16}{9}\left(\frac23\right)^t
\frac{1+2^{-N}}{1+3^{-N}}
\frac{3^{-t}-5^{-t}}{2^{-t}-5^{-t}}\right)\lambda^1
+2\lambda^2\\
&+\left(1-\frac59\left(\frac53\right)^t
\frac{1+5^{-N}}{1+3^{-N}}
\frac{2^{-t}-3^{-t}}{2^{-t}-5^{-t}}\right)\lambda^3
\Bigg]T.
\end{aligned}
\tag{11}
\]

All coefficients in each complete piece are nonzero. Indeed the
first electric coefficient is strictly between zero and

\[
\frac{32}{9}\left(\frac23\right)^t
\le\frac{32}{9}\left(\frac23\right)^4
=\frac{512}{729}<1.
\tag{12}
\]

For the third coefficient, use

\[
\frac{2^{-t}-3^{-t}}{2^{-t}-5^{-t}}
>1-\left(\frac23\right)^t\ge\frac59,
\qquad
\frac{1+5^{-N}}{1+3^{-N}}>\frac12.
\]

It therefore exceeds

\[
\frac{25}{162}\left(\frac53\right)^t
\ge\frac{25}{162}\left(\frac53\right)^6
=\frac{390625}{118098}>3.
\tag{13}
\]

The three electric coefficients are consequently distinct: the
first lies in `(0,1)`, the second equals `-1`, and the third
exceeds three. Their magnetic complements are likewise all
nonzero. Both complete columns obey the inherited coherent
adjoint `T_Phi^dagger = (-C gamma_0) T_Phi`.

Define the two complete auxiliary current marks by the same exact
linear identities `T_0 = gamma_0 chi^E` and
`S_0 = gamma_0 chi - 2T_0`. These are operator identities, with
all four output spinor positions retained. They do not impose
the original Wilson force, clover or cubic-contact dictionary on
this auxiliary system.

## 3. Both thermal images and both mixed responses cancel exactly

Let `r` run over the three explicitly retained transfer frequencies
`2,3,5`. For one full color column, the exact sum over the other
four canonical occupations gives its complete scalar readouts

\[
\frac{2}{N^3}\frac{r^{-t}+r^{-(N-t)}}{1+r^{-N}},
\qquad
\frac{2}{N^3}\frac{r^{-(N-t)}-r^{-t}}{1+r^{-N}}.
\tag{14}
\]

The four-spinor contraction gives both terms in (14), with their
fixed relative sign. The entire partition in (8) has been used.
In particular, the full current has

\[
\begin{aligned}
c_2(t)&=\frac2{N^3}\sum_{r\in\{2,3,5\}}
\frac{r^{-t}+r^{-(N-t)}}{1+r^{-N}},\\
c_1(t)&=\frac2{N^3}\sum_{r\in\{2,3,5\}}
\frac{r^{-(N-t)}-r^{-t}}{1+r^{-N}}.
\end{aligned}
\tag{15}
\]

The centered derivatives of the two terms in (14), respectively,
are exactly

\[
-\frac{r-r^{-1}}{N^3}
\frac{r^{-t}-r^{-(N-t)}}{1+r^{-N}},
\qquad
\frac{r-r^{-1}}{N^3}
\frac{r^{-t}+r^{-(N-t)}}{1+r^{-N}}.
\tag{16}
\]

For the mixed electric/full-current readouts, multiply (16) by
each corresponding complete coefficient in (10). The forward
orientation then has the common nonzero factor
`(8/3) 3^(-t)/(1+3^(-N))`, times the three coefficients in the
first exact identity below. Since `N-2t=t`, its reverse
orientation has the same common factor times the three
coefficients in the second identity:

\[
\frac{3^{-t}-5^{-t}}{2^{-t}-5^{-t}}
-1+
\frac{2^{-t}-3^{-t}}{2^{-t}-5^{-t}}=0,
\tag{17}
\]

\[
2^{-t}\frac{3^{-t}-5^{-t}}{2^{-t}-5^{-t}}
-3^{-t}+
5^{-t}\frac{2^{-t}-3^{-t}}{2^{-t}-5^{-t}}=0.
\tag{18}
\]

Thus both entire thermal orientations cancel in the summed
complete source, not just their difference:

\[
\boxed{\tau_1=0,\qquad\tau_2=0.}
\tag{19}
\]

No individual color contribution in either orientation vanishes.
The original linear current identities give the full auxiliary
values

\[
s_1=\partial_0^c c_2<0,\qquad
s_2=\partial_0^c c_1>0,
\qquad
\delta=0,\qquad s_2\tau_1-s_1\tau_2=0.
\tag{20}
\]

The products in (20) use two independently summed complete
64-state traces. They are not same-state or same-transition
products. Equations (19)–(20) locate this auxiliary example at
the mixed origin and a common numerator/determinant zero.

## 4. Every nonzero real combination has strict thermal positivity

Consider any nonzero real combination of the two entire columns
(10)–(11). Its coefficient at each of the three frequencies is
the same affine function of the corresponding electric coefficient.
A nonzero affine function cannot vanish at two distinct electric
coefficients. If its slope is zero, its nonzero constant vanishes
at none. Therefore at least two complete color columns, with
distinct positive frequencies, participate in every such
combination.

The centered derivative selfresponse is a sum of strictly positive
frequency weights times the squares of these real coefficients.
It is strictly positive. This proves strict positive definiteness
of the complete real electric/magnetic derivative Gram, not just
strict positivity of its diagonal.

For clarity the full-current Wronskian in (15) is exactly

\[
\boxed{\begin{aligned}
&c_1\partial_0^c c_1-c_2\partial_0^c c_2\\
&=\frac4{N^6}
\sum_{\substack{u,v\in\{2,3,5\}\\u<v}}
\frac{(v-v^{-1}-u+u^{-1})
\left[u^{-(N-t)}v^{-t}-u^{-t}v^{-(N-t)}\right]}
{(1+u^{-N})(1+v^{-N})}>0.
\end{aligned}}
\tag{21}
\]

Here `u,v` only enumerate the three retained frequencies. Each
displayed summand is positive because `v>u` and `N-2t=t>0`.
For any other real combination, the same complete pair sum has
each summand multiplied by the squares of its two corresponding
source coefficients. At least one pair remains strictly positive
by the preceding affine argument. Consequently every nonzero
real electric/magnetic combination has a strictly positive
self-Wronskian, including combinations that cancel one color
coefficient exactly. The source and state spaces are unchanged.

Equivalently the stronger constant-spinor-twist equality case
excluded in the inherited derivative-Gram theorem is also absent
for every such combination in this control. This is stronger
than the earlier two-frequency determinant control: in that
control some real combinations had only one frequency and zero
self-Wronskian, and its zero determinant was away from a
numerator zero.

There is no failure of the complete canonical anticommutation
algebra behind (19). Before the two displayed transfer factors
of each mark are attached, the full four-by-four matrix of mixed
contacts between the adjoint of the raw column in (9) and the
raw column in (10) is the sum of the three electric coefficients
times `I_4` and the identity on all 64 Fock states. By (12)–(13)
that scalar exceeds two. This entire contact matrix is therefore
strictly positive, while both mixed centered responses are zero.
The separate electric and magnetic canonical self-contact
matrices are also strictly positive sums of coefficient squares.

## 5. What is missing in the original signed problem

This example does not assert that the original Wilson electric
source has the coefficients (10). It has no compact gauge
integration, no original Wilson mass dependence, no clover
dictionary, and no original cubic force defect. It is not a
counterexample to physical origin exclusion, physical endpoint
signs, the running coupling, or the admissible small-ratio route.

Its precise implication is that strict derivative-Gram positivity,
strict self-Wronskians for every real source combination, the full
canonical algebra, a positive mixed equal-time contact matrix,
both thermal images, and the exact linear current readout
identities still permit a simultaneous integrated mixed zero.
An upper bound on a coherent source norm cannot turn these
structural facts into a lower signed mixed response by itself.

For the original model, (3) identifies an explicit possible place
to use stronger source-specific control: compare the complete
electric and magnetic derivative norms at the actual full-current
derivative signal on the possible-zero set. A direct signed bound
on either actual electric readout would also suffice for origin
exclusion there. No such physical inequality has been proved in
this component.

The original electric mark still contains both ordered endpoint
boundary pieces and the derivative of the full canonical density.
The original magnetic mark, both thermal arcs, the Pfaffian
polynomials on singular charts, all finite Ward contacts, and the
two independent histories remain in the physical problem. Neither
the auxiliary cancellation (19) nor unweighted character
orthogonality is substituted for a physical weighted mixed term.

Actual same-family numerator signs, determinant exclusion on their
possible-zero set, or the original regular small-ratio sequence
remain required. This investigation produces no actual mass
endpoint or sequence witness. The ledger, original criterion and
direct Ward lane are unchanged.

## Verification and provenance

The companion verifier constructs all six canonical operators on
all 64 occupation states, checks their entire anticommutation
algebra and all four coherent spinor positions, and evaluates the
complete marked thermal traces at `N=36,39` with `t=N/3` and
both neighboring separations. It verifies both zero responses,
the exact folded formulas, strict derivative Gram and Wronskians,
the positive mixed contact matrix, and the independent 4096-pair
numerator/determinant contractions. The finite rational checks
form one primary method group. The all-period proof is the exact
algebra (12)–(21), not extrapolation from those two periods.

The verifier evaluates zero original interacting Haar centers.
All seven immutable inputs are bound to the complete PR233 tree
by Git blob, byte count and SHA-256 in `source_provenance.json`.
The inherited verifier is an input for the exact canonical column
convention only; the new program imports no inherited verifier
code. No Lean or external human verification is claimed.

[gram]: inputs/original_electric_magnetic_derivative_gram.md
[zero]: inputs/original_ward_common_zero_geometry.md
[two-time]: inputs/physical_current_two_time_bound.md
[electric]: inputs/full_electric_wronskian_control.md
