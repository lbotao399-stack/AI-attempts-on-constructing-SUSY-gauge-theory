# A sharp two-time lower bound for the full physical Ward signal

26 November 2026, America/Los_Angeles. Human operator: Li Botao.  
Author: ChatGPT, GPT-6 Astra Pro, `/root/b08_force_signal`.  
Task: original Wilson–Majorana B08, Issue 15 / Issue 149.  
Scientific input: PR 166, `7dba9ad120ce6151420eb2d4e7b653d873c5bbac`.

## 1. Actual interacting statement

Retain the original full clover current \(\chi=\chi^E+\chi^B\),
\(S_0=\gamma_0\chi-2T_0\), the original readouts
\(c_i,s_i,b_i,\tau_i\), and the centered difference \(\partial_0^c\).
The gauge and Majorana integrations are complete. All four spinor entries,
all three adjoint colors, every clover leaf, every physical state, the
antiperiodic temporal gluino, and both thermal orientations remain.
Products of readouts use two independent complete integrations.

In the original transfer domain

\[
\beta=4/g^2>0,\qquad |m|\le 1/2592,
\qquad \kappa=\frac{1}{2(m+4)},
\tag{1}
\]

the following holds for every integer \(4\le t<\lfloor N/2\rfloor\):

\[
\boxed{\begin{aligned}
&c_1(t)\partial_0^c c_1(t)-c_2(t)\partial_0^c c_2(t)\\
&\quad\ge
\frac{N/2-t}{(N/2-t)^2-(N/2-\lfloor N/2\rfloor)^2}
\Big[
c_2(t)^2-c_1(t)^2
-c_2(\lfloor N/2\rfloor)^2+c_1(\lfloor N/2\rfloor)^2
\Big]\ge0.
\end{aligned}}
\tag{2}
\]

Every observable in (2) is evaluated at an ordinary integer lattice time.
No source at a fractional time is introduced. At the original B08
separation, for \(3\mid N\) and \(N\ge12\), (2) gives

\[
\boxed{\begin{aligned}
&c_1(N/3)\partial_0^c c_1(N/3)
-c_2(N/3)\partial_0^c c_2(N/3)\\
&\quad\ge
\begin{cases}
\displaystyle \frac{6}{N},&2\mid N,\\[2mm]
\displaystyle \frac{6N}{N^2-9},&2\nmid N
\end{cases}
\Big[
c_2(N/3)^2-c_1(N/3)^2
-c_2(\lfloor N/2\rfloor)^2+c_1(\lfloor N/2\rfloor)^2
\Big].
\end{aligned}}
\tag{3}
\]

The coefficient in (2) is the best universal coefficient supplied by
the established full-current spectral cone. This statement of optimality
does not assert that the original Wilson model attains it.

The two-time difference in brackets is strictly positive if and only if
the left side of (2) is strictly positive. The theorem does not prove
that either is strictly positive for every original Wilson parameter.
It supplies a quantitative lower bound after the full interacting
integration, with constants independent of the coupling, mass, volume,
and physical spectrum. A physical mass gap is not assumed.

## 2. Complete product-spectrum calculation

Equations (8)–(14) of the pinned
`sources/physical_current_discrete_wronskian.md` provide the canonical
two-step marked current, its coherent adjoint, the complete physical
trace, and the following folded spectral formulas. In their existing
notation, \(h=N/2-t\), \(E_j\ge0\) is an absolute transfer-energy
difference, and \(a_j,b_j\) are the complete current coefficients:

\[
\begin{aligned}
c_1(t)&=\sum_j a_j\sinh(hE_j),&
c_2(t)&=\sum_j b_j\cosh(hE_j),& b_j&\ge |a_j|,\\
\partial_0^c c_1(t)&=-\sum_j a_j\sinh(E_j)\cosh(hE_j),&
\partial_0^c c_2(t)&=-\sum_j b_j\sinh(E_j)\sinh(hE_j).
\end{aligned}
\tag{4}
\]

All equal absolute energies are combined with their complete
degeneracies. The zero-energy term has \(a_j=0\). The spinor matrix
elements defining \(a_j,b_j\) are unchanged from the pinned theorem;
they are full spinors. The factor in the centered difference is exactly
\(\sinh E_j\).

Multiplying the complete sums gives

\[
\begin{aligned}
c_2(t)^2-c_1(t)^2
={}&\frac12\sum_j(b_j^2-a_j^2)\cosh(2hE_j)
+\frac12\sum_j(b_j^2+a_j^2)\\
&+\sum_{E_i<E_j}(b_i b_j-a_i a_j)
 \cosh\!\bigl(h(E_i+E_j)\bigr)\\
&+\sum_{E_i<E_j}(b_i b_j+a_i a_j)
 \cosh\!\bigl(h(E_j-E_i)\bigr).
\end{aligned}
\tag{5}
\]

Every coefficient is nonnegative. In particular the value of (5)
decreases as the integer time moves toward the midpoint. Its difference
between \(t\) and \(\lfloor N/2\rfloor\) is the complete sum obtained
by replacing every displayed hyperbolic cosine by its value at \(h\)
minus its value at \(N/2-\lfloor N/2\rfloor\). The constant term
cancels exactly.

The same complete product gives the inherited exact identity

\[
\begin{aligned}
&c_1\partial_0^c c_1-c_2\partial_0^c c_2\\
={}&\frac12\sum_j(b_j^2-a_j^2)
 \sinh E_j\,\sinh(2hE_j)\\
&+\sum_{E_i<E_j}(b_i b_j-a_i a_j)
 \cosh\!\left(\frac{E_j-E_i}{2}\right)
 \sinh\!\left(\frac{E_i+E_j}{2}\right)
 \sinh\!\bigl(h(E_i+E_j)\bigr)\\
&+\sum_{E_i<E_j}(b_i b_j+a_i a_j)
 \cosh\!\left(\frac{E_i+E_j}{2}\right)
 \sinh\!\left(\frac{E_j-E_i}{2}\right)
 \sinh\!\bigl(h(E_j-E_i)\bigr).
\end{aligned}
\tag{6}
\]

The two extra hyperbolic cosine factors are at least one. Consequently
each coefficient of frequency \(E\) in the complete positive sum (5)
contributes at least its coefficient times
\(\sinh(E/2)\sinh(hE)\) to (6). Here \(E\) is only a nonnegative
real variable in the following scalar inequality; it is applied to
\(2E_j\), \(E_i+E_j\), and \(E_j-E_i\) without discarding any term.

For \(0\le v\le h\), the everywhere convergent series

\[
\frac{\sinh(vE)}{v}
=\sum_{k=0}^{\infty}\frac{v^{2k}E^{2k+1}}{(2k+1)!}
\le \frac{\sinh(hE)}{h}
\tag{7}
\]

uses its continuous value \(E\) at \(v=0\). Integration of (7) gives

\[
\begin{aligned}
&\cosh(hE)-\cosh\!\bigl((N/2-\lfloor N/2\rfloor)E\bigr)\\
&\quad=\int_{N/2-\lfloor N/2\rfloor}^{h} E\sinh(vE)\,dv\\
&\quad\le
\frac{h^2-(N/2-\lfloor N/2\rfloor)^2}{2h}
 E\sinh(hE)\\
&\quad\le
\frac{h^2-(N/2-\lfloor N/2\rfloor)^2}{h}
 \sinh(E/2)\sinh(hE).
\end{aligned}
\tag{8}
\]

The last step is \(E\le2\sinh(E/2)\). Apply (8) to every term
of (5), using (6). This proves (2). Substitution of \(h=N/6\)
and of the exact midpoint offsets \(0\) and \(1/2\) proves (3).

The physical two-step traces at the neighboring integer times are
absolutely convergent by the pinned source theorem. Their positive
\(b_j\) expansions and \(|a_j|\le b_j\) justify multiplication
and rearrangement of the full series. Equivalently, all nonnegative
double sums in (5)–(6) obey monotone convergence. No state cutoff or
modified source is used.

## 3. Strictness equivalence and the exact optimal coefficient

For a positive frequency and \(h>N/2-\lfloor N/2\rfloor\), the
hyperbolic-cosine difference in (8) is strictly positive. Thus the
two-time difference in (2) vanishes precisely when every positive
frequency coefficient in (5) vanishes. Inspection of the complete
nonnegative coefficients gives the same alternatives as (6):

1. The complete current has only zero absolute transition energy.
2. It has one positive absolute transition energy, no zero-energy
   contribution, and its combined coefficients satisfy \(|a_j|=b_j\).

For two occupied distinct energies, at least one of
\(b_i b_j-a_i a_j\) and \(b_i b_j+a_i a_j\) is positive; its
frequency in (5) is positive. For one positive energy,
\(b_j^2-a_j^2>0\) is exactly the remaining strict case.
This proves the claimed equivalence without an additional hypothesis.

To determine the best coefficient from this cone, retain the scalar
one-energy data \(a_1=0,b_1=1,E_1=E>0\) in the class (4).
This is a test of a universal inequality, not a replacement of the
physical current. The exact quotient is

\[
\frac{
\sinh E\,\sinh(hE)\cosh(hE)
}{
\cosh^2(hE)-
\cosh^2\!\bigl((N/2-\lfloor N/2\rfloor)E\bigr)
}.
\tag{9}
\]

Its exact limit as \(E\downarrow0\) is

\[
\frac{h}{h^2-(N/2-\lfloor N/2\rfloor)^2}.
\tag{10}
\]

For example, this follows by applying the second derivative at zero to
the numerator and denominator in (9); they give \(2h\) and
\(2[h^2-(N/2-\lfloor N/2\rfloor)^2]\), respectively.
Every larger universal coefficient therefore fails. For any positive
two-time difference the inequality in (2) itself is strict; the optimum
is a limiting coefficient, not an assumed spectral gap.

## 4. A direct lower enclosure for the original determinant

The exact full Ward identity is

\[
2(c_1\tau_2-c_2\tau_1)
=c_1\partial_0^c c_1-c_2\partial_0^c c_2+c_1b_2-c_2b_1.
\tag{11}
\]

The bare-mass-parallel contribution cancels identically. The complete
Gram estimate and interacting smoothing theorem in the pinned
`sources/interacting_time_smoothing.md`, equations (2)–(4), apply
for \(3\mid N\), \(N\ge18\), and \(t=N/3\). Combining them
with (3) yields the following unconditional lower enclosure:

\[
\boxed{\begin{aligned}
2(c_1\tau_2-c_2\tau_1)\ge{}&
\frac{N/6}{N^2/36-(N/2-\lfloor N/2\rfloor)^2}
\Big[c_2(N/3)^2-c_1(N/3)^2\\
&\hspace{23mm}-c_2(\lfloor N/2\rfloor)^2
+c_1(\lfloor N/2\rfloor)^2\Big]\\
&-\Bigg[(c_2^2-c_1^2)\Bigg\{
\frac{c_2}{\lfloor N/6\rfloor^2}
\Big[
-\ell_2\!\left(\mathcal G^{S_0,S_0}
 (N/3-\lfloor N/6\rfloor)\right)\\
&\hspace{36mm}
+2\ell_2\!\left(\mathcal G^{S_0,S_0}(N/3)\right)
-\ell_2\!\left(\mathcal G^{S_0,S_0}
 (N/3+\lfloor N/6\rfloor)\right)
\Big]-s_2^2\Bigg\}\Bigg]^{1/2}.
\end{aligned}}
\tag{12}
\]

Every readout without an explicit time argument is at the original
\(t=N/3\). The radicand is nonnegative by the complete Gram theorem.
All three supercurrent selfcorrelations and the subtraction \(-s_2^2\)
remain. In particular no absolute local mass term has been substituted
for the signed transverse Ward defect.

Equation (12) is an estimate on the actual physical data, with no
separate bound postulated on an interacting/reference comparison.
It gives a positive determinant margin whenever its displayed right
side is positive. This note does not prove that positivity throughout
the required mass interval or on the prescribed coupling trajectory.

The signal power is exact. Multiplying (3) by \(N^9/g^4\) gives

\[
\begin{aligned}
&\frac{N^9}{g^4}
\bigl[c_1\partial_0^c c_1-c_2\partial_0^c c_2\bigr]\\
&\quad\ge
\begin{cases}
6,&2\mid N,\\[1mm]
\displaystyle\frac{6N^2}{N^2-9},&2\nmid N
\end{cases}
\frac{N^8}{g^4}
\Big[c_2(N/3)^2-c_1(N/3)^2
-c_2(\lfloor N/2\rfloor)^2+c_1(\lfloor N/2\rfloor)^2\Big].
\end{aligned}
\tag{13}
\]

No lower bound on the dimensionless expression on the right of (13)
is inferred. Establishing it and controlling the full negative term
in (12) remain actual-model tasks.

## 5. Why operator independence does not supply the missing strictness

The following is an auxiliary canonical calculation, not Wilson
clover dynamics. It tests the proposed implication from positive
transfer, full spinor adjoints, operator independence, and the exact
linear Ward structure alone.

Use the complete six-complex-mode Fock space, of dimension \(64\),
with the original two canonical coherent modes per adjoint color.
The canonical number operator is \(\sum_{j=1}^{6}c_j^\dagger c_j\).
Take the strictly positive transfer

\[
T=2^{-\sum_{j=1}^{6}c_j^\dagger c_j},\qquad
Z_N=(1+2^{-N})^6.
\tag{14}
\]

Use the complete four-component coherent Majorana spinor of each color
in the same frame as the pinned adjoint relation (9). Its annihilation
coherent row is the canonical annihilation row itself; the creation row
is its adjoint with that frame's charge-conjugation signs. There is no
additional field normalization in this auxiliary calculation. Let the full
marked \(\chi\) have color weights \(1,1,1\), and the full marked
\(\chi^E\) have color weights \(1,2,3\). Both marks have one factor
\(T\) on each side. Thus all three colors, all four spinor positions,
and all six canonical modes participate. Define \(T_0=\gamma_0\chi^E\)
and \(S_0=\gamma_0\chi-2T_0\) as full marked-operator identities.

For each mode, the sum over the other five occupation numbers is
exactly \((1+2^{-N})^5\). The two possible orientations of the
marked transition contribute \(2^{-t}\) and \(2^{-(N-t)}\).
With the same displayed common normalization \(1/(N^3Z_N)\), the
complete trace therefore gives

\[
\begin{aligned}
c_2(t)&=\frac{6\bigl(2^{-t}+2^{-(N-t)}\bigr)}
 {N^3(1+2^{-N})},\\
c_1(t)&=\frac{6\bigl(2^{-(N-t)}-2^{-t}\bigr)}
 {N^3(1+2^{-N})},\\
c_2(t)^2-c_1(t)^2
&=\frac{144\,2^{-N}}{N^6(1+2^{-N})^2}>0,\\
c_1(t)\partial_0^c c_1(t)-c_2(t)\partial_0^c c_2(t)&=0.
\end{aligned}
\tag{15}
\]

The normalization \(1/N^3\) in this auxiliary example is simply the
same common positive factor; the 64-state system is not identified
with an \(N^3\)-site Wilson lattice. Every marked transition has
the single positive absolute energy \(\log2\) and the saturated
spinor coefficient \(a_1=-b_1\).

The color scalar product of \((1,1,1)\) with \((1,2,3)\) is
twice its scalar product with itself. Consequently all complete mixed
traces satisfy

\[
\begin{aligned}
\tau_1&=2\partial_0^c c_2,&
\tau_2&=2\partial_0^c c_1,\\
s_1&=-3\partial_0^c c_2,&
s_2&=-3\partial_0^c c_1,\\
c_1\tau_2-c_2\tau_1&=0,&
s_2\tau_1-s_1\tau_2&=0.
\end{aligned}
\tag{16}
\]

Both \(\chi\) and \(S_0\) are nonzero and their full spinor
operators are linearly independent: their color rows are
\((1,1,1)\) and \((-1,-3,-5)\), respectively, with the indicated
invertible \(\gamma_0\) on the second row. The canonical fields
are independent and the surrounding \(T\) factors are invertible
in this complete finite space. Each of their thermal self-pairings
is strictly positive. Setting the complete defect operator to
\(-\partial_0^c S_0-m\chi\) retains the exact Ward equation and
does not change (15)–(16).

This calculation excludes an inference from these algebraic premises
to a strictly positive determinant. It makes no claim that the
auxiliary defect is the Wilson force or that these sources obey the
Wilson clover and gauge identities. Those additional dynamics are
precisely what a proof of fixed-regulator strictness must still use.
The earlier failure of the kinetic-character argument is preserved in
`sources/strictness_attempt.md`.

## 6. Verification and remaining scope

`verify_physical_current_two_time_bound.py` checks the exact source
bytes and Git blobs, the positive product-spectrum identity, the
discrete Wronskian factor, the arbitrary-degree rational generating
identity behind the scalar inequality, the exact even/odd constants,
and its sharp limiting coefficient. It evaluates complete rational
64-state transfer traces with four marked spinor entries and every
possible odd transition, at periods \(12,15,18,21,24,27\).
It checks (2)–(3), and for periods at least 18 checks (12) directly
with all three supercurrent selfcorrelations. Separately it checks
the complete six-mode canonical example (14)–(16).

The negative controls reject replacement of the discrete product
calculation by a continuum Leibniz rule, omission of the backward
thermal orientation, and doubling the optimal scalar coefficient.
The finite trace calculations test the algebra in complete auxiliary
spaces; they are not evaluations of the interacting Wilson gauge
integral. The analytic proof, not a finite mode sample, establishes
(2)–(3) and (12) for the complete original physical law.

Author verification command, run from this component directory:

```sh
python3 -I -B verify_physical_current_two_time_bound.py --check
```

The frozen certificate contains 107 named exact assertions. Its
finite checks and the analytic theorem have the separate scopes just
specified; this author replay is not an independent review.

The remaining B08 obligations include a positive actual signal margin,
the transverse defect bound relative to that signal, the mass and
coupling responses, endpoint signs, and closure of the prescribed
trajectory in its common transfer and blocking domain. No new
fixed-regulator strictness theorem, trajectory theorem, B08 completion,
or score change is claimed. This component requires a separately
attributed scope review.

`source_registry.json` records every imported source by immutable
commit, repository path, exact byte count, SHA-256, and Git blob.

