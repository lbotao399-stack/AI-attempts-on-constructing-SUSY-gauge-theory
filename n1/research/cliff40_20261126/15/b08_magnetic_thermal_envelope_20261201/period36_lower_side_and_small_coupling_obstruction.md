# The declared lower side at period 36 has the opposite ordered sign

1 December 2026, Asia/Shanghai. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/negative_endpoint`.
Issue 149, task cliff40-15, Wilson–Majorana B08.3.
Research continuation input: `9942eea8a4cdf52620a997b54ae41ccb4e47ddd1`.
Ordered-source input: PR207, `375d6163f41b28920b69e719b300b5aaa38eb3a5`.
Internal AI review is separate. No new scientific completion credit.

The declared lower side is `m=-1/2592`, with every three-divisible
`N>=36` retained. The exact fixed-period calculation below shows a
strictly **positive** complete original numerator at this side when
`N=36` and the coupling is sufficiently small. Consequently, reducing
the fixed running constant towards zero cannot establish the declared
negative-side theorem on the whole regulator family. This statement
does not decide the sign at the prescribed running constant one.

## 1. All six original rows in the independent replay

The source [finite-period determinant theorem][determinant], equations
(3), (10), and (12)–(15), identifies all six original normalized
rows divided by `g^2` at fixed `N` in the limit `g` tending to zero.
The inherited subscript zero denotes precisely that limit. It does
not denote the bare mass or an auxiliary scalar prescription.

The independent program enumerates all `36^3=46656` original spatial
momentum labels. Exact reflection and permutation symmetry combine
identical scalar values into 1329 nonzero orbit values; their
multiplicities are obtained by that full enumeration. The separate
compact harmonic term has multiplicity one. No momentum, spinor
output, thermal image, clover plane, or harmonic term is removed.

The program evaluates the complete undifferentiated `T_0` and `S_0`
rows directly at the three integer times `11,12,13`. It forms their
centered differences by subtracting the actual neighboring values
and dividing by two. This differs from the inherited verifier's use
of the simplified hyperbolic derivative formula. The original full
source traces are summed **before** either independent-history
product is formed.

Every arithmetic operation has exact integer outward rounding at
180 binary digits. The value of pi follows from Machin's arctangent
identity with rational alternating-series bounds. Each cosine has a
rational Taylor remainder; every square root is enclosed by integer
square roots. These elementary-function enclosures do not truncate
the physical source or mode sum.

At the declared lower mass, the output gives

\[
\boxed{
\frac{11953691203986458236592564421670}{10^{35}}
<\mathfrak m_{36,0}(-1/2592)
<\frac{11953691203986458236592564421671}{10^{35}}.
}
\tag{1}
\]

The complete numerator and determinant are separately positive:

\[
\begin{aligned}
s_{2,0}\tau_{1,0}-s_{1,0}\tau_{2,0}
&>
\frac{1885459920731446124398822028102943671423}
{191561942608236107294793378393788647952342390272950272}>0,\\
c_{1,0}\tau_{2,0}-c_{2,0}\tau_{1,0}
&>
\frac{126184281561675989334491016215046641990357981}
{1532495540865888858358347027150309183618739122183602176}>0.
\end{aligned}
\tag{2}
\]

The companion receipt contains both rational endpoints of each
enclosure and all six original rows. Thus the sign in (1) is not
created by division by a negative determinant. The result independently
replays the wider inherited enclosure
`119 < 10^6 mathfrak m_{36,0}(-1/2592) < 120` from
[the finite endpoint theorem][finite]; its already established
mathematics is not awarded again.

## 2. An explicit whole-cap reference determinant floor

Equation (28) of the inherited [determinant theorem][determinant]
applies at `N=36` throughout the original signed cap. Its constants
can be reduced to a rational floor without numerical evaluation.
For every `|m|<=1/2592`,

\[
\begin{gathered}
1+\frac1{2592}+\frac{2\pi^2}{81}<\frac54,
\qquad \sinh(2/3)>\frac23,
\qquad \sinh^2\pi<\frac14e^{2\pi},\\
\frac1{\sqrt{1-1/2592}}<\frac{2592}{2591},
\qquad 36|\log(1+m)|\le\frac{36}{2591},\\
2\pi+\frac{2\pi}{\sqrt{1-1/2592}}
 +\frac{2\pi^2}{9(1-1/2592)}
 +36|\log(1+m)|<15.
\end{gathered}
\tag{3}
\]

The last inequality follows by substituting `pi<22/7` and doing
exact rational arithmetic. Substitution into that determinant
theorem and then `e<3` give

\[
\begin{aligned}
\delta_{36,0}(m)
&>\frac{1152(2/3)\,4}{(5/4)^2\,36^9}\,e^{-15}\\
&>\frac{49152}{25\cdot3^{15}\cdot36^9}
 =\boxed{\frac1{400\cdot3^{32}}}>0.
\end{aligned}
\tag{4}
\]

The [finite endpoint theorem][finite] independently proves the
complete-cap derivative bounds

\[
\frac{49}{50}<\partial_m\mathfrak m_{36,0}(m)<\frac{53}{50}.
\tag{5}
\]

Combining (1) and (5), the reference quotient has its minimum
at the declared lower side and is strictly above `119/10^6`
throughout the cap. Together with (4), this gives

\[
\begin{aligned}
\mathfrak m_{36,0}(m)&>\frac{119}{10^6},\\
s_{2,0}\tau_{1,0}-s_{1,0}\tau_{2,0}
&>\frac{119}{400000000\cdot3^{32}}
\qquad (|m|\le1/2592).
\end{aligned}
\tag{6}
\]

Equation (5) is an attributed inherited result, not a new derivative
calculation. The new elementary reduction (4) and the independent
direct-image replay (1) make the finite-prefix obstruction explicit.

## 3. The actual fixed-period interacting consequence

The same [fixed-period source theorem][finite] proves convergence
of the six rows divided by `g^2`, uniformly with their first mass
derivatives on the compact original cap. The determinant floor (4)
permits division. Therefore there is one strictly positive coupling
threshold, uniform over this cap at the **fixed period 36**, such
that below it

\[
\begin{aligned}
\delta_{36}(m,g)&>
 \frac{g^4}{800\cdot3^{32}},\\
\mathfrak m_{36}(m,g)&>\frac{119}{2000000},\\
\frac{P_{36}(m,g)}{Z_{36}(m,g)^2}
&>\frac{119g^4}{1600000000\cdot3^{32}}
\qquad(|m|\le1/2592).
\end{aligned}
\tag{7}
\]

The original signed partition is positive here, and
`widehat delta=Z^2 delta`. Thus (7) retains the actual original
numerator and determinant and both independent integrations.
It proves strict positivity of the entire numerator throughout
the cap for this weak-coupling neighborhood, as well as the absence
of a cap root there.

For the original running prescription at this cutoff,

\[
g_{36}^2=\frac{K_0}{\log36},\qquad
\beta_{36}=\frac{4\log36}{K_0},
\tag{8}
\]

there is consequently a strictly positive interval of constants
`K_0` adjoining zero on which (7) holds. On that interval, the
normalized numerator lower bound is exactly

\[
\boxed{
\frac{P_{36}(m,g_{36})}{Z_{36}(m,g_{36})^2}
>\frac{119K_0^2}
 {1600000000\cdot3^{32}(\log36)^2}>0.
}
\tag{9}
\]

In particular the declared negative-side supplier cannot hold
for **all sufficiently small positive** choices of `K_0` while
keeping this lower side and the full family `3|N, N>=36`.
The obstruction occurs at the actual first required cutoff;
it is not an exchange of large-volume and weak-coupling limits.

The width of this coupling neighborhood is not quantified by the
imported convergence theorem. Therefore neither `K_0=1` nor
`beta=4 log36` is covered by assertion. The actual physical
numerator at that coupling remains unevaluated. This note cannot
be used to remove `N=36`, change the declared family, or claim
that the desired original running sequence does not exist.

## 4. Why reflection does not supply the missing negative side

The inherited exact [mass-reflection audit][reflection] retains
the full Wilson insertion under the axial change of variables.
The even-period staggering sends the original mass to `-8-m`
and changes both spatial sink sums to their staggered Fourier
weights; it preserves the numerator sign. The new positive-endpoint
polynomial has degree `12N^4-2N/3`, which is even. Its positive
highest coefficient therefore also gives a positive far negative
tail. None of these facts supplies an original negative numerator
at `m=-1/2592`.

No duplicate reflection verifier or new reflection theorem is
claimed. This observation identifies the remaining physical
calculation: a signed estimate for the full original source at
the declared coupling, rather than a formal mass reflection or
a smaller unspecified running constant.

## Verification and attribution

Executed:

```sh
python3 -I -B verify_period36_original_lower_side.py
```

The program checks the complete fixed-period lower-side sum and
the rational reductions in (3)–(4). It uses no external numerical
library and writes no files unless its output is redirected.
The result is `pass`. This independent replay is verification of
inherited reference mathematics, with zero new primary method
groups and zero scientific completion points. It does not evaluate
the full interacting Haar integral at `beta=4 log36`. No Lean or
formal proof-assistant certification is claimed.

[finite]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/finite_ward_endpoints.md
[determinant]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_physical/determinant/all_period_reference_determinant.md
[reflection]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_bv_anchor_20261130/reflection/complete_mass_reflection_anchor_audit.md
