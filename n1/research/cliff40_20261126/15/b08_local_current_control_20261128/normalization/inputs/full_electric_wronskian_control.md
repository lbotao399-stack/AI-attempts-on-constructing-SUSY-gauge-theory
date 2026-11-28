# The original electric determinant is controlled by the full-current Wronskian

27 November 2026, America/Los_Angeles. Human operator: Li Botao.  
Author: ChatGPT, GPT-6 Astra Pro, `/root/b08_force_signal`.  
Original Wilson B08, Issue 149 under Issues 15 and 104.  
Input: `1dec137e4844d857daa04947614ccaa66dc733da`, PR166.

## 1. Statement on the unchanged physical law

Keep the full original compact Wilson integral, adjoint Majorana
field, clover, physical Gauss constraint, periodic gauge and spatial
spin structure, and antiperiodic gluino time. The currents and
readouts have exactly their meanings in
[the original condition, sections 1--2](sources/original_condition.md).
In particular,

\[
\chi=\chi^E+\chi^B,\qquad T_0=\gamma_0\chi^E,
\qquad S_0=\gamma_0\chi-2T_0,
\qquad \delta=c_1\tau_2-c_2\tau_1.
\tag{1}
\]

There is no change of probe or source normalization. Let T be the
original canonically normalized physical transfer and let
\(T_{\chi^E}\) be its **complete two-step** electric marked kernel,
with the same outer factors and all four based temporal clover
leaves as the full kernel in equation (8) of
[the Wronskian theorem](sources/physical_current_discrete_wronskian.md).
These are existing source-map notations applied to the original
electric term of (1). It remains a full four-spinor column. A column
and its adjoint in the following products contract all original
spinor positions; \(\operatorname{Tr}_{\rm physical}\) retains the
complete physical Hilbert space. As in that theorem,
\(Z_N=\operatorname{Tr}_{\rm physical}T^N\).

For

\[
3\mid N,\quad N\ge18,\quad \beta=4/g^2>0,
\quad |m|\le1/2592,\quad 6\le t<N/2,
\tag{2}
\]

with integer t, the new inequality is

\[
\boxed{\begin{aligned}
|c_1\tau_2-c_2\tau_1|^2
\le{}&\left(\frac N2-t\right)
\frac{c_2(t)\,[c_1\partial_0^cc_1-c_2\partial_0^cc_2]}{N^3Z_N}\\
&\quad\times\operatorname{Tr}_{\rm physical}\!\left[
 T^{N-t-4}[T^2,T_{\chi^E}]^\dagger
 T^{t-4}[T^2,T_{\chi^E}]
\right].
\end{aligned}}
\tag{3}
\]

All readouts without an argument are at t. The original prescription
\(t=N/3\) satisfies (2). The physical trace in (3) is nonnegative.
Both electric half-clovers and every derivative of their complete
coefficient remain inside \(T_{\chi^E}\).

The last trace is exactly the following difference of **three full
selfcorrelations**, without a new partition or a changed period:

\[
\begin{aligned}
&\operatorname{Tr}_{\rm physical}\!\left[
 T^{N-t-4}[T^2,T_{\chi^E}]^\dagger
 T^{t-4}[T^2,T_{\chi^E}]
\right]\\
={}&\operatorname{Tr}_{\rm physical}\!\left[
 T^{N-t}T_{\chi^E}^\dagger T^{t-4}T_{\chi^E}
 -2T^{N-t-2}T_{\chi^E}^\dagger T^{t-2}T_{\chi^E}
 +T^{N-t-4}T_{\chi^E}^\dagger T^{t}T_{\chi^E}
\right].
\end{aligned}
\tag{4}
\]

The same positive trace can be written with the original marked
\(T_0\) current in both commutators: source linearity gives
\([T^2,T_{T_0}]=\gamma_0[T^2,T_{\chi^E}]\), and
\(\gamma_0^\dagger\gamma_0=I_4\) cancels between the two factors.

Thus (3) is an estimate on actual, completely integrated original
data. It is not an assumption about a comparison with a reference
law. Positivity of \(c_2\) follows from
[the full-current faithfulness theorem](sources/full_physical_chi_faithfulness.md).
The earlier Wronskian theorem supplies nonnegativity of its bracket.
Consequently

\[
\boxed{\begin{aligned}
c_1\partial_0^cc_1-c_2\partial_0^cc_2=0
&\ \Longrightarrow\ 
 c_1\tau_2-c_2\tau_1=0,
 \quad s_2\tau_1-s_1\tau_2=0,\\
c_1\tau_2-c_2\tau_1\ne0
&\ \Longrightarrow\ 
 c_1\partial_0^cc_1-c_2\partial_0^cc_2>0.
\end{aligned}}
\tag{5}
\]

In particular every nonzero-denominator interval supplied by
[the accepted running-domain theorem](sources/original_ward_running_domains.md)
has a strict Wronskian. Equation (3) also gives its quantitative lower
bound by division when the original determinant is nonzero; then its
complete electric response trace must be positive as well.

This direction of implication supplies no lower bound for the mixed
determinant itself. Section 4 gives complete finite negative controls
for that converse. No B08.2.2 or new score is claimed.

## 2. The full spinor tensor calculation

The full electric term separately obeys the same coherent adjoint as
the full current. This follows plane by plane from equations (6)--(9)
of the pinned Wronskian proof: the temporal clover reflection sign
is combined with its actual \(\gamma_0\gamma_i\) coefficient.
All color rows and both source orderings remain. The original six
scalar readouts are real at real parameters by
[the complete-minor reality argument](sources/ward_review.md),
under “Simultaneous-coupling bound and determinant crossover”.
That pointwise gamma-matrix argument also applies to the linear electric term.
This physical reality matters for the mixed correlation below.

Use the existing complete physical transfer eigenvalues, folded
transition energies \(E_j\ge0\), and \(h=N/2-t>0\) of the pinned
Wronskian proof. For each unequal-eigenvalue pair the two full
transition columns, with the **same** positive normalization, are

\[
\left[\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}
 {N^3Z_N}\right]^{1/2}\langle r|T_\chi|s\rangle,
\qquad
\left[\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}
 {N^3Z_N}\right]^{1/2}\langle r|T_{\chi^E}|s\rangle.
\tag{6}
\]

Equal-energy contributions use the complete corresponding squared
matrix elements once. Every positive energy and every equal-energy
term is retained. Repeated energies need not be combined.

For the first column, its squared norm and negative \(\gamma_0\)
quadratic form give the existing \(b_j,a_j\). For an electric/full
mixed readout they are replaced by the real parts of the inner
products of the first and second displayed columns, with the same
minus sign for \(\gamma_0\). Both thermal orientations therefore
give exactly the same \(\cosh(hE_j)\) and \(\sinh(hE_j)\)
factors as in equation (11) of that proof. The imaginary parts of
the unfolded mixed amplitudes cancel by the physical reality just
stated; they are not discarded from a complex amplitude by assumption.
The centered difference is exactly multiplication by
\(-\sinh E_j\), with cosh and sinh exchanged.

For two transition labels i and j, the full tensor multiplier that
occurs in \(c_1\tau_2-c_2\tau_1\) is

\[
\sinh E_j\left[
 \cosh(hE_i)\sinh(hE_j)I_{16}
 -\sinh(hE_i)\cosh(hE_j)(\gamma_0\otimes\gamma_0)
\right].
\tag{7}
\]

Its first tensor argument contains the two complete full-current
columns from (6); its second tensor argument has the electric column
in the j position. The real part of the full sum of these tensor
pairings is precisely the original determinant. With a full-current
column in all four places it is precisely the original Wronskian.
Because the latter tensor is unchanged by swapping i and j, its
multiplier can be replaced by the average of (7) and its swapped
expression. The average is

\[
\begin{aligned}
\frac12\Big[&
 \{\sinh E_j\cosh(hE_i)\sinh(hE_j)
   +\sinh E_i\cosh(hE_j)\sinh(hE_i)\}I_{16}\\
&-\{\sinh E_j\sinh(hE_i)\cosh(hE_j)
   +\sinh E_i\sinh(hE_j)\cosh(hE_i)\}
     (\gamma_0\otimes\gamma_0)\Big].
\end{aligned}
\tag{8}
\]

This is positive semidefinite. To verify this without changing the
spinor tensors, use only
\((\gamma_0\otimes\gamma_0)^2=I_{16}\) and its Hermiticity.
The two scalar combinations of the coefficients in (8) are

\[
\frac12(\sinh E_j-\sinh E_i)
                 \sinh[h(E_j-E_i)],\qquad
\frac12(\sinh E_j+\sinh E_i)
                 \sinh[h(E_j+E_i)].
\tag{9}
\]

Both are nonnegative. This calculation uses the full Clifford
identity; it does not remove any of the sixteen tensor positions.

More precisely, the square of the full matrix (7) is bounded in
positive matrix order by the full matrix (8) multiplied by

\[
2h\,\sinh^2E_j\cosh[h(E_i+E_j)].
\tag{10}
\]

The complete scalar verification is as follows:

\[
\begin{aligned}
|\sinh[h(E_j-E_i)]|
&\le h|E_j-E_i|\cosh[h|E_j-E_i|]\\
&\le h|\sinh E_j-\sinh E_i|\cosh[h(E_i+E_j)],\\
\sinh[h(E_i+E_j)]
&\le h(E_i+E_j)\cosh[h(E_i+E_j)]\\
&\le h(\sinh E_i+\sinh E_j)\cosh[h(E_i+E_j)].
\end{aligned}
\tag{11}
\]

The first inequalities integrate cosh between zero and its argument;
the second use \(\cosh u\ge1\) and \(\sinh u\ge u\) for
\(u\ge0\). Squaring the scalar values of (7), namely
\(\sinh E_j\sinh[h(E_j-E_i)]\) and
\(\sinh E_j\sinh[h(E_i+E_j)]\), and applying (11) proves
the asserted bound with (9)--(10). It includes every equality case,
including \(E_i=E_j\) and \(E_j=0\).

For arbitrary full spinor tensor arguments, this matrix inequality
gives Cauchy--Schwarz with the first quadratic form (8) and the
second scalar quadratic form (10). For a positive scalar (10), this
follows by completing the square in the second argument: the
remaining first quadratic form is (8) minus the square of (7)
divided by (10), which is nonnegative by the inequality just proved.
If (10) vanishes, (7) vanishes, so that pair contributes zero.
No inverse of a singular current or transfer operator is required.

Sum this Cauchy--Schwarz inequality over the complete pair of
transition indices. Its first factor is the full Wronskian. For
the second factor use

\[
\cosh[h(E_i+E_j)]
\le2\cosh(hE_i)\cosh(hE_j).
\tag{12}
\]

The sum over the first column then gives exactly \(c_2(t)\).
The remaining electric-column sum, with multiplier
\(\sinh^2E_j\cosh(hE_j)\), is **one quarter** of the normalized
trace difference in (4), because

\[
\cosh[(h+2)E]-2\cosh(hE)+\cosh[(h-2)E]
=4\sinh^2E\cosh(hE).
\tag{13}
\]

The factors in (10), (12), and (13) give
\(2h\cdot2\cdot\tfrac14=h\), which is the exact constant in
(3). The imaginary part is immaterial only because the original
determinant is real; section 4 records an explicit negative control
for omitting that premise.

All sums above are the complete trace sums. Their relevant absolute
moments are finite by the original two-step source smoothing and
the nonnegative powers in (2)--(4). The second Cauchy--Schwarz factor
is bounded by the product of these finite positive traces. Thus the
argument applies directly to their complete square-summable column
families. It requires no finite representation selection, no physical
spectral gap, and no comparison to a source-free state.

## 3. Consequences and their exact direction

Equation (4) follows independently by expanding both commutators
and cycling only the powers of the same T in the trace. This also
checks its signs, powers and normalization. Its positivity is the
positivity of the trace of a full operator times its adjoint with
positive transfer powers on the two sides.

If the Wronskian vanishes, (3) forces the actual determinant to
vanish. The two exact original identities from equation (18) of
the pinned Wronskian theorem are

\[
\begin{aligned}
c_1(s_2\tau_1-s_1\tau_2)
 +(\partial_0^cc_2)(c_1\tau_2-c_2\tau_1)
&=\tau_1(c_1\partial_0^cc_1-c_2\partial_0^cc_2),\\
c_2(s_2\tau_1-s_1\tau_2)
 +(\partial_0^cc_1)(c_1\tau_2-c_2\tau_1)
&=\tau_2(c_1\partial_0^cc_1-c_2\partial_0^cc_2).
\end{aligned}
\tag{14}
\]

The second line and the proved \(c_2>0\) give the numerator
conclusion in (5). This uses the complete source identity (1).
The cubic Ward defect and its contacts are not altered; the original
Ward relation connecting them to these amplitudes remains exactly
the original one.

The first new implication in (5) rules out the Wronskian equality
cases **on an already established physical nonzero-denominator
domain**. It does not prove their absence at all masses or couplings.
The latter all-parameter strictness would require an independent
actual-model argument. An absolute lower bound for the Wronskian
does not reverse (3). In particular it cannot replace the physical
electric/full-current cross estimate required in B08.2.2.

## 4. Complete finite obstruction to the converse

This is an auxiliary canonical operator example. It tests complete
thermal reflection, both spinor readouts, both current pieces and
the exact linear current identities. It is not a Wilson gauge
integral and does not claim the Wilson clover source dictionary.
The auxiliary space is the same complete six-complex-mode Fock
space used in section 5 of
[the earlier two-time bound](sources/physical_current_two_time_bound.md).
All 64 states and the full four-spinor Majorana column of each of
the three colors remain. Its coherent adjoint is the same
\(-C\gamma_0\) as the physical source.

Put two canonical modes in each color. Use the positive transfer

\[
T=2^{-\sum_{j=1}^{4}c_j^\dagger c_j}
  3^{-\sum_{j=5}^{6}c_j^\dagger c_j},
\qquad Z_N=(1+2^{-N})^4(1+3^{-N})^2.
\tag{15}
\]

The marked full spinor and its two complete pieces are

\[
\begin{aligned}
T_\chi&=T(\lambda^1+\lambda^2+\lambda^3)T,\\
T_{\chi^E}&=T\left[\frac23(\lambda^1+\lambda^2)
                              +\frac38\lambda^3\right]T,\\
T_{\chi^B}&=T\left[\frac13(\lambda^1+\lambda^2)
                              +\frac58\lambda^3\right]T.
\end{aligned}
\tag{16}
\]

Here \(\lambda^a\) is that existing complete canonical coherent
Majorana column, including both creation and annihilation rows with
their fixed charge-conjugation signs. Both marks contain their
original two T factors. All electric and magnetic coefficients in
(16) are strictly positive. Each piece has a strictly positive
thermal self-pairing, and their mutual thermal pairing is positive.
The exact original \(T_0,S_0\) identities in (1) are imposed on
the full marked columns; these do not remove either piece.

The complete trace, including both thermal orientations and every
other mode's occupation sum, is

\[
\begin{aligned}
c_2(t)&=\frac1{N^3}\left[
 \frac{4(2^{-t}+2^{-(N-t)})}{1+2^{-N}}
 +\frac{2(3^{-t}+3^{-(N-t)})}{1+3^{-N}}\right],\\
c_1(t)&=\frac1{N^3}\left[
 \frac{4(2^{-(N-t)}-2^{-t})}{1+2^{-N}}
 +\frac{2(3^{-(N-t)}-3^{-t})}{1+3^{-N}}\right].
\end{aligned}
\tag{17}
\]

The common \(1/N^3\) here is the same positive normalization used
in the earlier auxiliary example, not a claim that 64 states form
the original spatial lattice. Equation (17) gives \(c_2>|c_1|\).
There are exactly two occupied positive absolute energies, with
the existing folded data

\[
\begin{aligned}
E_1&=\log2,&
b_1&=\frac{8\,2^{-N/2}}{N^3(1+2^{-N})},&a_1&=-b_1,\\
E_2&=\log3,&
b_2&=\frac{4\,3^{-N/2}}{N^3(1+3^{-N})},&a_2&=-b_2.
\end{aligned}
\tag{18}
\]

These \(a_j,b_j\) are folded spectral coefficients, not the
original Ward readouts \(b_i\) of the cubic defect. The complete
Wronskian is strictly positive for \(t<N/2\):

\[
c_1\partial_0^cc_1-c_2\partial_0^cc_2
=\frac7{12}\,b_1b_2\sinh[h\log(3/2)]>0.
\tag{19}
\]

For (16), the mixed determinant is instead exactly

\[
\begin{aligned}
c_1\tau_2-c_2\tau_1
&=b_1b_2\sinh[h\log(3/2)]
 \left[\frac38\frac43-\frac23\frac34\right]\\
&=0.
\end{aligned}
\tag{20}
\]

Neither the electric response pair nor the Ward numerator vanishes:
both electric coefficients are positive, so
\(\tau_1<0\) and \(\tau_2>0\) for \(t<N/2\).
Then (14), \(c_2>0\) and (19)--(20) imply
\(s_2\tau_1-s_1\tau_2>0\).

Keeping the first two electric coefficients at \(2/3\), replace
the third by \(1/4\) or \(1/2\), and change the magnetic third
coefficient to its exact complement. Every coefficient of both
pieces is still positive. The same full trace now gives respectively

\[
\frac{c_1\tau_2-c_2\tau_1}
 {c_1\partial_0^cc_1-c_2\partial_0^cc_2}
=-\frac27,\qquad +\frac27.
\tag{21}
\]

Thus reflection positivity, a strict full-current Wronskian,
positive electric and magnetic pairings, and the exact full linear
Ward structure do not impose a sign or a nonzero lower bound on
the mixed determinant. Actual Wilson dynamics must supply the
remaining cross-current control.

### Necessary reality and centered-difference controls

For the earlier complete single-frequency transfer
\(T=2^{-\sum_{j=1}^6c_j^\dagger c_j}\), the full current has
zero Wronskian. The auxiliary full source
\(T_{\chi^E}=i\gamma_0T_\chi\) still obeys the same coherent
adjoint, because \(-C\gamma_0\) anticommutes with \(\gamma_0\).
Its mixed readouts are complex and

\[
\tau_1=i\partial_0^cc_1,\qquad
\tau_2=i\partial_0^cc_2,
\qquad
\delta=i(c_1\partial_0^cc_2-c_2\partial_0^cc_1)\ne0.
\tag{22}
\]

This is outside the real physical Wilson readout family. It checks
why a same-adjoint assertion alone cannot justify replacing the
real part in section 2 by an arbitrary complex absolute value.

In (20) the equality uses the exact centered factors
\(\sinh\log2=3/4\) and \(\sinh\log3=4/3\).
A continuum derivative would replace the zero bracket by
\((3/8)\log3-(2/3)\log2\), which is strictly negative because
\(3^9=19683<65536=2^{16}\). Dropping the reverse thermal
orientation in (17) would give \(c_1=-c_2\) and a zero Wronskian,
contradicting the full value (19). Both changes are detected by the
checker; neither is made in the physical theorem.

## 5. What the unsuccessful strictness routes still lack

The prior full-current faithfulness proof detects a nonzero local
first-order source coefficient by commuting its complete middle
expression with a gauge-invariant plaquette trace. That argument
does not determine which differences of interacting transfer
energies the marked current occupies. The old complete
single-frequency example already shows that row-wise current
nonvanishing and \(c_2>|c_1|\) allow a zero Wronskian.

For actual-model strictness one would have to exclude the conserved
case or the saturated single-positive-frequency identity

\[
T^2T_\chi-2\cosh(E)\,TT_\chi T+T_\chi T^2=0
\tag{23}
\]

for the full marked source, exactly as recorded in
[the earlier strictness attempt](sources/strictness_attempt.md).
Kinetic character gaps and local electric contacts do not by
themselves exclude (23) after the interacting density, full
magnetic term and all source-coefficient derivatives are retained.
This component has not established such an all-parameter exclusion.

The new implication (5) excludes these cases where the original
denominator is already nonzero. The converse obstruction (20)--(21)
is stronger than the earlier zero-Wronskian example, but remains
an auxiliary algebraic obstruction. It does not prove a physical
zero of the Wilson determinant.

The existing B08.2.2 requirement remains the absolute normalized
original determinant scale and conditioning on the actual tuning
domains. This note supplies neither that anchor nor the relation
of a generic regular interval to a critical trajectory. The
current accepted score therefore stays 40.3 on this component's
evidence. No scoring refinement is proposed.

## Verification scope

The author executed both commands from this component directory:

```sh
python3 -I -B verify_full_electric_wronskian_control.py --write
python3 -I -B verify_full_electric_wronskian_control.py --check
```

Both exited zero. The frozen replay reported **125 named exact
checks; certificate unchanged**. Ten complete source files are
included in those checks. The companion checker verifies the full tensor identities,
the commutator/three-time identity and the factor in (3), and
evaluates complete 64-state thermal traces for the auxiliary
examples, including every spinor row, color, state and thermal
orientation. It tests (3) on additional complete noncommuting
source matrices and detects the reality, time-difference and
thermal-image failures stated above. The analytic inequalities
(11), complete physical trace convergence and original source
identification are proved in the text; no finite fixture replaces
those arguments or evaluates the Wilson gauge integral.

The exact current-head tree, independent source observations and
unaltered source copies are recorded in `source_observation.json`
and `source_registry.json`. A distinct internal AI review is
required before accepting this bounded theorem. No external human
or formal proof verification is claimed.
