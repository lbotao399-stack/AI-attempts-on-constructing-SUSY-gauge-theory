# Complete compact initial residual margin at the original Ward clock

2 December 2026. Task `cliff40-16`, Issue 150, PR 292.
Human operator: Li Botao. Author: OpenAI ChatGPT, GPT-6 Astra Pro,
coordinating `/root`. Scientific input:
`adc7d29c6d646b400995891e069f0dcb967f2a25`.
Distinct internal AI review is recorded separately.

**Result.** The complete compact ordered weak-coupling limit satisfies
the strict initial heavy-residual bound at the original clock, with
an all-period squared-norm factor `4/9`. The exact null-reader subtraction
can only improve that bound. This is a reference estimate; it does not
bound the interacting residual at `beta=4 log N` and earns no score.

## 1. Statement with the original readers

Use the original parameters
\[
m=-\frac12,\qquad t=N/3,\qquad 3\mid N,\quad N\ge36.
\tag{1}
\]
Here every source reading means the complete compact ordered leading
coefficient: first divide the original finite-cutoff reading by its
signed vacuum and its common positive coupling factor, then take the
weak-coupling limit at this fixed cutoff. This is the limit established
in [the compact source theorem][compact], including the central
holonomy commutator covariance. It is not the noncompact photon model
with its old spatial-zero term.

Keep the original full currents `chi=chi^E+chi^B`, the complete marked
inner product, and the existing original-clock readers
\[
c_2=\langle\chi,\chi\rangle_t,\quad
c_1=\langle\chi,\gamma_0\chi\rangle_t,\quad
G_+=-\partial_0^c c_2,\quad
W=G_+c_2+(\partial_0^cc_1)c_1.
\tag{2}
\]
The weight is the unchanged matrix
`G_+ I+(partial_0^c c_1) gamma_0` formed from these compact-leading
readers at `t`, with all four spinor outputs retained. The calculation
below proves its positivity at every period in (1).

The concurrently published [initial null-reader calculation][null],
equation (19), gives the derivative lower bound in this same form.
That result is inherited; an independent derivation in this work
confirmed it and is not counted as a new theorem. The new upper
bound is
\[
\boxed{\begin{aligned}
&\Big\langle\partial_0^c\chi+\frac34\gamma_0(\chi^E-\chi^B),
 [G_+I+(\partial_0^cc_1)\gamma_0]
 [\partial_0^c\chi+\tfrac34\gamma_0(\chi^E-\chi^B)]\Big\rangle_t\\
&\qquad<\frac49\,
\frac{[G_+^2-(\partial_0^cc_1)^2]W}{c_2^2-c_1^2}.
\end{aligned}}
\tag{3}
\]
The entire residual is bounded before any scalar subtraction.
Consequently its minimum after subtracting a complex scalar multiple
of the complete null reader `gamma_0 chi` satisfies (3) as well.

The existing numerator identity and the derivative lower bound give
the strict compact-leading margin
\[
\boxed{\frac{P}{Z_N^2}
<-\frac29\,
\frac{[G_+^2-(\partial_0^cc_1)^2]W}{c_2^2-c_1^2}<0.}
\tag{4}
\]
In compact vacuum-divided units the left side is simply the numerator
of those leading rows. Writing `P/Z_N^2` makes its relation to the
original raw determinant explicit. All common source units must be
restored consistently on both sides; both sides have the same fourth
power of the source unit.

To obtain the factor in (4), take the square root of (3), which costs
`2/3` times the square root of the derivative lower bound. The original
identity multiplies minus the derivative norm squared plus its pairing
with the residual by `2/3`. This quadratic decreases above the lower
endpoint. Substitution gives `(2/3)(-1+2/3)=-2/9`.

## 2. Complete electric/magnetic covariance and derivative

The inherited complete pole and four-leaf clover variables are
`E`, `B`, `C`, `E_f`, `omega`, `x`, and the common positive mode weight
from [the original finite thermal formula][thermal], equations (1)–(2),
and [the negative-mass extension][wide], equations (7)–(12).
The original two temporal readers are labelled `sigma=+1,-1`;
the original fermion and photon orientations are `f,g=+1,-1`.
Both readers, every orientation, and all spatial modes are summed.
No reader or physical spinor field is removed.

For one such mode and orientation, the complete electric, magnetic,
and interference entries, before the common positive weight, are
\[
E(1-f\sigma x),\qquad B(1+f\sigma x),\qquad fgC.
\tag{5}
\]
Their sum with twice the last entry is the original complete current
norm. Their first plus last entry is the original electric/full
mixed reading. The clover identity in [the negative-mass proof][wide]
gives
\[
C^2\le EB(1-x^2).
\tag{6}
\]
Thus this entire two-current covariance is positive semidefinite,
including its mixed term, for both signs and all four orientations.

The original centered derivative multiplier is exactly
`-sinh(f E_f+g omega)`. Therefore the complete heavy-residual norm
in a mode has numerator
\[
\begin{aligned}
&[-\sinh(fE_{\rm f}+g\omega)+3\sigma/4]^2 E(1-f\sigma x)\\
&+[-\sinh(fE_{\rm f}+g\omega)-3\sigma/4]^2 B(1+f\sigma x)\\
&+2[\sinh^2(fE_{\rm f}+g\omega)-9/16]fgC.
\end{aligned}
\tag{7}
\]
Equation (6) proves nonnegativity of the complete expression (7).
Its individual interference summand is retained with its sign.

At spatial zero the original compact covariance gives electric
`2 p_sigma(0)/3` and magnetic `p_(-sigma)(0)/3`, with zero mixed
entry. Their centered derivative multipliers are respectively
`-3 sigma/4` and `+3 sigma/4`. Both contributions to the complete
heavy residual are therefore exactly zero. They remain nonzero in
the full current norms and their first derivatives, and are retained
there. In the positive scaling `N^4 2^(N/3)`, their source values are
the exact forward and backward expressions used in the frozen
compact verifier.

The quantities `p_+` and `p_-` below are those two existing complete
current readings. They obey
\[
c_2=p_++p_-,\qquad c_1=p_+-p_-,\qquad
G_++\partial_0^cc_1=-2\partial_0^cp_-,\qquad
G_+-\partial_0^cc_1=-2\partial_0^cp_+.
\tag{8}
\]
The derivative lower bound in (3) is evaluated without interval
cancellation as
\[
\frac{(\partial_0^cp_+)(\partial_0^cp_-)W}{p_+p_-}.
\tag{9}
\]
The exact enclosures prove both `p_sigma>0` and
`partial_0^c p_sigma<0`. Thus (8) proves the positive weight used in
(3). Its coefficients remain frozen at the original clock while
evaluating every norm.

## 3. Entire finite prefix

`verify_compact_initial_transverse.py` uses the immutable original
176-bit outward rational arithmetic, Machin formula for pi, signed
Taylor remainders, integer square roots and integer powers of the
thermal poles. It sums each momentum exactly once by its permutation
and independent sign multiplicities, including the single Nyquist
sign when the period is even. The total multiplicity is asserted to
equal `N^3` at every period.

For every `N=36,39,...,93`, it computes the seven complete rows:
current norm, centered current derivative, centered electric/full
mixed reading, derivative squared norm, electric norm, magnetic norm,
and electric/magnetic interference. Their common omitted `N^-3`
factor cancels in every stated ratio. It forms the independent-row
determinant before evaluating the weighted residual.

The largest certified upper endpoint for the ratio of the full
residual squared norm to (9) is
\[
\frac{422297248738}{10^{12}}<\frac49,
\tag{10}
\]
attained as the upper enclosure at `N=36`. All twenty periods are
in the receipt; no monotonicity in the period is assumed. At `N=36`
the transverse ratio itself lies strictly between
\[
\frac{422184371330}{10^{12}}
\quad\hbox{and}\quad
\frac{422184371331}{10^{12}}.
\tag{11}
\]
The minimum is computed with its exact complex scalar formula; the
compact covariance is real here because the original complete pole
entries (5) are real. Reality is not assumed for the interacting
source Gram in the accompanying general theorem.

The finite code checks the full residual by the exact identity
\[
\begin{aligned}
&\|[G_+I+(\partial_0^cc_1)\gamma_0]^{1/2}
 [\partial_0^c\chi+\tfrac34\gamma_0(\chi^E-\chi^B)]\|_t^2\\
={}&\|[G_+I+(\partial_0^cc_1)\gamma_0]^{1/2}\partial_0^c\chi\|_t^2
 +3P/Z_N^2\\
&+\tfrac9{16}\|[G_+I+(\partial_0^cc_1)\gamma_0]^{1/2}
                      (\chi^E-\chi^B)\|_t^2,
\end{aligned}
\tag{12}
\]
with precisely the original matrix weight. The uniform checker
independently uses the direct mode expression (7).

## 4. All remaining periods by reciprocal-period intervals

`verify_compact_uniform_transverse.py` retains the original uniform
enclosure construction in [the compact matrix proof][uniform].
It encloses every mode with `|n_i|<=32` on each of the four complete
intervals of `1/N`, including zero in the last one. There are
`65^3-1=274624` nonzero modes in this explicit cube. The entire
complement is bounded and added below.

The inherited exact inequalities are
\[
E_{\rm f}\ge\log2,\qquad e^{E_{\rm f}}<9,\qquad
e^\omega<14,\qquad N\omega\ge3|n|.
\tag{13}
\]
In particular every centered derivative multiplier has absolute value
less than `63`. The absolute clover numerator bound in Section 4 of
[the negative-mass proof][wide] is
\[
40w+\frac{32}{3}w\sinh\omega.
\tag{14}
\]
Here `w=sum_i(1-cos k_i)` is the source's spatial pole variable.
Equation (14) bounds both
the complete `chi^E+chi^B` norm and the complete `chi^E-chi^B` norm:
changing the interference sign leaves this absolute bound unchanged.
The same source's denominator, thermal divisor and four-orientation
estimates, with (13), consequently bound either norm per spatial mode
by `1160 |n| exp(-|n|)` in the positive scale `N^4 2^(N/3)`.

On the shell `q=max_i |n_i|`, the number of modes is at most
`26q^2`, and `q<=|n|<2q`. Since `exp(-1)<3/8`, the entire norm
complement is at most
\[
60320\sum_{q=33}^{\infty}q^3(3/8)^q
=\frac{1245406750845874976184579}
        {38685626227668133590597632000}.
\tag{15}
\]
This bounds both of the full source combinations just described.
On the same complete complement, the derivative norm is at most
`63` times the current norm. The triangle inequality for the entire
residual thus makes its squared-norm tail at most `(63+3/4)^2`
times (15), exactly
\[
\frac{3239302958950120813056089979}
     {24758800785707605497982484480}.
\tag{16}
\]
No mode in this complement is set to zero. First derivative rows
receive the symmetric interval with radius `63` times (15), the
current norm receives the interval from zero to (15), and the full
residual norm receives the interval from zero to (16).

The direct mode calculation (7), together with these complete tails,
gives the following rational upper endpoints for the ratio in (3):

| Entire period interval | Upper endpoint for full residual squared norm divided by (9) |
|---|---:|
| `96<=N<=128` | `241807796156/10^12` |
| `128<=N<=192` | `145959775053/10^12` |
| `192<=N<=384` | `73426686628/10^12` |
| `384<=N<infinity` | `24765544143/10^12` |

Each is strictly less than `4/9`. The reciprocal-period enclosures
hold on intervals, not on sampled cutoffs. The original backward
fermion term has a zero lower enclosure at the limiting endpoint;
its positive upper enclosure remains in every calculation.

## 5. Replay and remaining physical estimate

The source manifest binds the immutable proof and arithmetic bytes.
With those complete source files in the named cache, run:

```sh
python3 -I -B verify_compact_initial_transverse.py \
  --source-cache source-cache \
  --period 36 39 42 45 48 51 54 57 60 63 66 69 72 75 78 81 84 87 90 93 \
  --output compact_initial_transverse_prefix.json
python3 -I -B verify_compact_uniform_transverse.py \
  --source-cache source-cache --output compact_initial_uniform_transverse.json
```

The full source content and both thermal arcs are retained. The
native heavy residual contains differentiated and cubic contributions
when written through the exact interacting Ward equations; the
compact calculation evaluates the leading coefficient of this same
complete current combination. It does not delete such terms from
the interacting law.

The accompanying initial-bound theorem applies to that actual law at
`beta=4 log N`, conditional on positive original reader weight, but
its explicit upper constant is much too large to imply (3).
Transferring this compact strict margin to the original normalized
residual at the prescribed coupling remains unproved. Fixed-cutoff
continuity gives only a sufficiently large coupling threshold for
each cutoff; no uniform bound on that threshold is supplied here.
The score therefore remains `1012/25=40.48`.

[compact]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/adc7d29c6d646b400995891e069f0dcb967f2a25/n1/research/november_b08_ward_sign_20261202/compact_negative_thermal.md
[thermal]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8acf787e26b8e7dd12e973d5f33c1361e8da886e/n1/research/openai_november_reproduction_20261201/majorana_elimination/finite_thermal_critical_mass.md
[wide]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/adc7d29c6d646b400995891e069f0dcb967f2a25/n1/research/november_b08_ward_sign_20261202/wide_negative_thermal_comparator.md
[uniform]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/adc7d29c6d646b400995891e069f0dcb967f2a25/n1/research/november_b08_ward_sign_20261202/compact_uniform_matrix_margin.md
[null]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4c0b7dd456020c8b721e2b034e493e4e83934808/n1/research/november_b08_ward_sign_20261202/null_reader_20261202/transverse_heavy_residual.md
