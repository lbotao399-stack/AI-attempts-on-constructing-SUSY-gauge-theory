# The full compact Ward reference signal requires a centered mass window

26 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/b08_physical_slope`.
Issue149 / PR166, Wilson–Majorana B08. Inspected main:
`96ed5dd0ef900f1f511f68ef41460427bc97c39f`; preceding owned packet:
`ccb6a64cf2389a91575fad98a52d820d5fbf77ad`.

**Result.** The complete compact weak-coupling reference from PR81 has
explicit upper bounds at the original current-signal scales, uniform
in the period and the signed mass interval. Its scaled determinant
decays exponentially in `N |log(1+m)|`, with only a linear prefactor.
Together with the existing bounded-scaled-mass lower bound, this
identifies precisely the reference mass windows that retain a uniform
positive determinant margin. In particular the unshifted bare-mass
reference loses its signal on every negative `1/log N` trajectory.
This statement concerns the complete original reference amplitudes,
including their compact harmonic term; it is not a bound on the
interacting determinant and does not prove B08.

## 1. Original reference and claim

Keep every field, clover plane, spinor coordinate, spatial momentum,
and thermal image. The original probe is the full `chi`, with the
two original traces `tr(C .)` and `tr(C gamma_0 .)`. The sinks are
`chi`, `partial_0^c T_0`, and `partial_0^c S_0`. Use

\[
 3\mid N,\qquad N\ge9,\qquad t=N/3,\qquad |m|\le1/2592.
 \tag{1}
\]

The subscript zero has its existing meaning:

\[
 (c_{i,0},\tau_{i,0},s_{i,0})
 =\lim_{g\downarrow0}g^{-2}(c_i,\tau_i,s_i),\qquad
 \delta_{N,0}=c_{1,0}\tau_{2,0}-c_{2,0}\tau_{1,0}.
 \tag{2}
\]

The full compact reference identification and its fixed-period order
are the input [PR81, §§1–3](sources/compact_ward_root.md). The exact
finite Fourier expressions, including the harmonic zero-spatial mode,
are [the preceding determinant proof, §§2–3](sources/all_period_reference_determinant.md).
Their source identities are pinned in `source_registry.json`.

For either original trace, the new bounds are

\[
 \boxed{N^4|c_{i,0}(m)|
 \le 6\cdot10^9
       \exp[-N|\log(1+m)|/3],}
 \tag{3}
\]
\[
 \boxed{N^5\max\{|\tau_{i,0}(m)|,|s_{i,0}(m)|\}
 \le4\cdot10^{14}[1+N|\log(1+m)|]
       \exp[-N|\log(1+m)|/3],}
 \tag{4}
\]
\[
 \boxed{0<N^9\delta_{N,0}(m)
 \le5\cdot10^{24}[1+N|\log(1+m)|]
       \exp[-2N|\log(1+m)|/3].}
 \tag{5}
\]

The strict positive lower sign is the prior theorem, not a new use of
reflection positivity. Constants here are deliberately conservative;
their uniformity and mass exponent, rather than their numerical size,
are the point of this calculation.

## 2. The exact lower energy and full fermion images

Use the existing dispersion variables of the preceding proof:

\[
 w=\sum_{j=1}^3(1-\cos k_j),\quad
 S^2=\sum_{j=1}^3\sin^2k_j,\quad b=1+m+w,
 \quad\cosh\omega_b=1+w,
 \quad\cosh\omega_f=\frac{b^2+1+S^2}{2b}.
 \tag{6}
\]

The notation `1+m` is left explicit. Direct algebra gives

\[
 \begin{aligned}
 2b\bigl[\cosh\omega_f-\cosh|\log(1+m)|\bigr]
 &=[2+(1+m)-(1+m)^{-1}]w\\
 &\quad+2\sum_{i<j}(1-\cos k_i)(1-\cos k_j)\ge0.
 \end{aligned}
 \tag{7}
\]

Indeed `1+m>1/2`, and the bracket in the first line is positive
throughout that range.
Thus every spatial mode, including the zero mode, obeys

\[
                  \omega_f\ge |\log(1+m)|.
 \tag{8}
\]

The full spinor temporal propagator is the existing expression

\[
 Y(t,-\boldsymbol k)=U(t)\gamma_0
      +iH(t)\sum_j\sin k_j\gamma_j
      +(b-\cosh\omega_f)H(t)I,
 \tag{9}
\]

where `U,H` retain both antiperiodic images, as in the cited formula.
The exact identity

\[
 \sinh^2\omega_f-(b-\cosh\omega_f)^2=S^2
 \tag{10}
\]

and the full Euclidean Clifford relation bound each image coefficient
of `Y` by `3/(2b)`. For `0<t<=N/2` this yields

\[
 \|Y(t,-\boldsymbol k)\|
 \le\frac{3}{1+m}e^{-t\omega_f}.
 \tag{11}
\]

For the nonzero spatial modes, the denominator `sinh omega_f` is
strictly positive. The zero mode at `m=0` is treated by its exact
finite powers in §5, so no division by zero is made.

## 3. Complete clover residues and the central difference

At either boson pole, the full six-plane curl has electric row
coefficients `h_i sinh omega_b` and `cosh(omega_b/2) sin k_i`, and
magnetic row coefficients `h_j sin k_i`, `h_i sin k_j`, where
`h_i=cos(k_i/2)`. Its squared Frobenius norm is at most

\[
 \begin{aligned}
 &3\sinh^2\omega_b
 +(1+w/2)\sum_i\sin^2 k_i
 +2\sum_i\sin^2 k_i\\
 &\qquad\le4\sinh^2\omega_b+4w
 \le6\sinh^2\omega_b.
 \end{aligned}
 \tag{12}
\]

The color trace is three. Consequently the operator norm of the full
six-by-six curvature numerator at either pole is at most
`18 sinh^2 omega_b`. The residue denominator is `2 sinh omega_b`.
The polynomial quotient of the original electric clover is supported
at time distances at most one; `t,t-1,t+1` in (1) are outside that
support. The original contact is therefore absent at these declared
separations, not removed from the source functional.

For every nonzero spatial grid mode, `N omega_b>=2`. Both periodic
images remain, and `1/(1-exp(-N omega_b))<=2`. The complete curvature
matrix in the preceding source convention therefore satisfies

\[
             \|X(t,\boldsymbol k)\|
             \le36\sinh\omega_b\,e^{-t\omega_b}.
 \tag{13}
\]

There are at most 36 plane pairs. Each of the original four-spinor
traces costs at most `4 ||Y||`, since the plane matrices, the current
gamma matrix, and the two trace matrices have operator norm one.
Equations (11)–(13) give the nonzero-mode contribution

\[
 |c_{i,0}|_{\text{nonzero modes}}
 \le\frac{15552}{(1+m)N^3}
 \sum_{\boldsymbol k\ne0}\sinh\omega_b
                e^{-t(\omega_b+\omega_f)}.
 \tag{14}
\]

The same estimate applies before the time difference to either
original current. To take the difference, use its exact action on
each of the four products of boson and fermion images. Its multiplier
has absolute value at most `sinh(omega_b+omega_f)`.
This is a calculation on the images, not differentiation of an upper
bound. On the signed mass interval,

\[
 \cosh\omega_f<8,\qquad
 \sinh\omega_f\le27[|\log(1+m)|+\sinh\omega_b],
 \tag{15}
\]

and hence

\[
 \sinh(\omega_b+\omega_f)
 \le200[|\log(1+m)|+\sinh\omega_b].
 \tag{16}
\]

For completeness, `cosh omega_f=b/2+(1+S^2)/(2b)<8` follows from
`b<15/2`, `b>1/2`, and `S^2<=3`. Also

\[
 \sinh\omega_f=
 \frac{\sqrt{[(m+w)^2+S^2][(b+1)^2+S^2]}}{2b}
 \le9\sqrt{2m^2+14w}.
 \tag{17}
\]

Here `w<=6`, `S^2<=2w`, and `[(b+1)^2+S^2]<81` in the actual cap.
Use `|m|<=2|log(1+m)|` and
`sinh omega_b=sqrt(w(w+2))>=sqrt(2w)` to get (15).
Since `cosh omega_b<=7`, (16) follows from
`8+7*27=197<=200` and `7*27=189<=200`.

Combining (14)–(16), either differentiated current has nonzero-mode
absolute value at most

\[
 \frac{3110400}{(1+m)N^3}e^{-N|\log(1+m)|/3}
 \sum_{\boldsymbol k\ne0}
 \left[\sinh^2\omega_b+
       |\log(1+m)|\sinh\omega_b\right]e^{-N\omega_b/3}.
 \tag{18}
\]

## 4. Exact spatial sum bounds

Use the full centered spatial grid `k=2 pi n/N` with integer vectors
`n`; at an even-period boundary choose either existing representative.
Every summand is retained. The elementary inequalities

\[
 \sinh\omega_b\le2|\boldsymbol k|,
 \qquad \omega_b\ge|\boldsymbol k|/\pi
 \tag{19}
\]

hold on the entire centered cube. The first uses
`w<=|k|^2/2` and `w+2<=8`. For the second,
`w>=2|k|^2/pi^2`, and
`2 arsinh(sqrt(w/2))>=sqrt(w/2)` because `w<=6`.
Thus the sums are bounded by the full integer lattice sums

\[
 \sum_{\boldsymbol k\ne0}\sinh\omega_b e^{-N\omega_b/3}
 \le\frac{4\pi}{N}
       \sum_{n\in\mathbb Z^3\setminus\{0\}}|n|e^{-2|n|/3},
 \tag{20}
\]
\[
 \sum_{\boldsymbol k\ne0}\sinh^2\omega_b e^{-N\omega_b/3}
 \le\frac{16\pi^2}{N^2}
       \sum_{n\in\mathbb Z^3\setminus\{0\}}|n|^2e^{-2|n|/3}.
 \tag{21}
\]

The max-norm shell of radius `r>=1` has `24r^2+2` points, and on
it `r<=|n|<2r`. Since `exp(-2/3)<2/3`, exact geometric differentiation
gives

\[
 \sum_{r\ge1}r(2/3)^r=6,\quad
 \sum_{r\ge1}r^2(2/3)^r=30,\quad
 \sum_{r\ge1}r^3(2/3)^r=222,\quad
 \sum_{r\ge1}r^4(2/3)^r=2190.
 \tag{22}
\]

Consequently the two integer-lattice sums in (20) and (21) are at
most, respectively,

\[
            48\cdot222+4\cdot6=10680,
 \qquad     96\cdot2190+8\cdot30=210480.
 \tag{23}
\]

No spatial momentum, including the high-momentum Wilson modes, is
replaced by its small-momentum expression.

## 5. Compact harmonic mode and the final constants

At spatial zero the existing compact reference has electric curvature
`-2/N` and magnetic curvature `1/N`. Its exact fermion entries are
the finite powers of `1+m` displayed in the preceding proof. At
`t=N/3` their absolute values are bounded by
`exp(-t |log(1+m)|)/(1+m)`. The largest full undifferentiated trace
coefficient is 36. Thus the zero mode contributes at most

\[
 \frac{36}{(1+m)N^4}e^{-N|\log(1+m)|/3}
 \tag{24}
\]

to any of the undifferentiated channels. The differentiated currents
carry an additional exact `sinh |log(1+m)|`, at most
`2|log(1+m)|` in the cap. Their zero-mode bound is therefore

\[
 \frac{72|\log(1+m)|}{(1+m)N^4}
          e^{-N|\log(1+m)|/3}.
 \tag{25}
\]

This keeps both the nonconstant electric residue and the constant
compact-curvature contribution. At `m=0` the current difference of
this mode vanishes exactly while its undifferentiated trace remains.

The unsimplified complete estimates obtained from (14), (18), and
(20)–(25) are

\[
 N^4|c_{i,0}|
 \le\frac{36+664381440\pi}{1+m}
             e^{-N|\log(1+m)|/3},
 \tag{26}
\]
\[
 \begin{aligned}
 N^5\max\{|\tau_{i,0}|,|s_{i,0}|\}
 &\le\frac{10474831872000\pi^2
       +(72+132876288000\pi)N|\log(1+m)|}{1+m}\\
 &\qquad\times e^{-N|\log(1+m)|/3}.
 \end{aligned}
 \tag{27}
\]

Using `pi<4` and `(1+m)^(-1)<2`, the constant in (26) is below
`5315051592<6*10^9`. The constant and linear coefficients in (27)
are below `335194619904000` and `1063010304144`, respectively;
both are below `4*10^14`. These are (3)–(4). Finally the two terms
of the original determinant give (5), since

\[
        2(6\cdot10^9)(4\cdot10^{14})<5\cdot10^{24}.
 \tag{28}
\]

## 6. Exact consequence for the reference mass coordinate

For any sequence of masses in (1), a positive uniform scaled
reference determinant margin is equivalent to a bounded scaled
reference mass:

\[
 \boxed{\inf_N N^9\delta_{N,0}(m_N)>0
       \quad\Longleftrightarrow\quad
       \sup_N N|m_N|<\infty.}
 \tag{29}
\]

For the reverse implication, use the preceding proof's explicit
lower bound (30), with the displayed finite supremum as its fixed
scaled-mass parameter. For the forward implication, (5) tends to
zero along any subsequence on which `N|log(1+m_N)|` tends to infinity.
Since

\[
 \frac{|m|}{1+1/2592}\le|\log(1+m)|
        \le\frac{|m|}{1-1/2592},
 \tag{30}
\]

an unbounded sequence `N|m_N|` would give such a subsequence.
Finitely many permitted periods do not affect either statement.

A quantitative version follows from
`(1+x)exp(-x/3)<=3` for `x>=0`. If
`N^9 delta_(N,0)>=d>0`, then

\[
 N|\log(1+m)|\le3\log\!\left(\frac{15\cdot10^{24}}{d}\right).
 \tag{31}
\]

The symbols `x` and `d` in this paragraph are a one-variable
calculus argument and a specified numerical margin, not additional
field or source coordinates.

In particular, on the original bare coupling prescription
`g_N^2=K_0/log N`, if `m_N<=-c g_N^2` for a fixed `c>0`, then

\[
 \begin{aligned}
 N^4|c_{i,0}(m_N)|
  &\le6\cdot10^9
       \exp\!\left[-\frac{cK_0N}{3\log N}\right],\\
 N^9\delta_{N,0}(m_N)
  &\le15\cdot10^{24}
       \exp\!\left[-\frac{cK_0N}{3\log N}\right].
 \end{aligned}
 \tag{32}
\]

Both right sides decay faster than every inverse power of `N`.
Thus any proposed bounded multiplicative comparison with these
unshifted bare-mass reference channels cannot also transfer a
strict positive canonically scaled interacting signal on such a
sequence. This is a limitation of that reference comparison, not a
claim that the interacting signal itself vanishes.

For a mass-compensated comparison, (29) applies to the mass actually
inserted in the reference propagator. Keeping the compensating
interaction, its original sources and all its mass/coupling
derivatives is still required. Equations (29)–(32) do not construct
that compensation or price its connected error.

## 7. Novelty, verification and unchanged B08 scope

PR81 already proves ordered weak-coupling roots and their `N^-4`
location for every sufficiently large fixed period, as well as an
actual near-zero-mass signal-suppression theorem on simultaneous
coupling bands. PR163 already has its constructive period-42 root,
positive bare slope and coupling derivatives. None is relabeled as
new here. The new result is the explicit upper estimate (3)–(5)
for the complete reference at *all masses in the signed cap*, and
the two-sided reference signal-window characterization (29).

The original signed mixed current determinant has no general
positivity inference from the current Gram matrices; the previous
[spectral calculation](sources/thermal_alignment_obstruction.md)
retains that distinction. No physical endpoint sign, interacting
slope, full coarse integral, or prescribed critical trajectory is
proved here. The common physical partition cancels from the Ward
ratio; no separate quantitative partition lower-bound condition is
introduced. Original fixed-bare RC and fixed-output RC' remain
distinct. B08 stays open and the accepted Wilson score stays 40.

Run `python3 -I -B verify_reference_signal_mass_window.py --check`.
The exact verifier checks the Wilson energy identities and their
rational bounds, complete pole-curl norm accounting, thermal image
differences, all spatial shell budgets and integer constants, and
the immutable source files. The all-period proof is the analytic
argument above; finite fixtures do not establish an interacting
theorem or constitute formal proof-assistant verification.
