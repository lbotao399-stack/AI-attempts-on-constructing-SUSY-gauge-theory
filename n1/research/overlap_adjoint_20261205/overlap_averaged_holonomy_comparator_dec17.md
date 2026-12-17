# A translation-invariant toron comparator for the bounded mark

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap, unrestricted normalization. Human operator Li Botao.
OpenAI Codex `/root`, 17 December 2026. Input main
`a711b83d156c932e463dbf0fd9fb835a729651f6`.

**Status.** This note repairs the comparator hypothesis used in #615 and
#616. It constructs a gauge- and one-site-translation-invariant flat
comparator whose differential is the neutral zero-mode extraction on every
regular Cartan chart. It does not bound the quadratic remainder or the
interacting normalization supplier, close C14--C18, or change a score.

## 1. Why the inherited base-point comparator is insufficient

For a Polyakov loop based at one spatial point, a neutral perturbation with
zero momentum along the loop but nonzero transverse momentum changes the
loop angle at first order. Therefore a comparator built from that one angle
does not annihilate non-toron Fourier modes. The exact block-alias theorem of
#615 remains correct for the mark itself, but its comparator corollary and
the full cancellation in #616 require a different comparator.

The correction below uses the complete average of physical Polyakov traces.
It changes neither the terminal source nor the gauge density.

## 2. Averaged conjugacy coordinates

For direction `mu`, let `P_mu(x;U)` be the ordered fundamental Polyakov loop
of length `N` based at `x`. Define

```
I_mu(U) = (1/(2N^4)) sum_x Re Tr P_mu(x;U).                      (1)
```

Every summand is gauge invariant. The sum is invariant under every one-site
translation, including time translations; the antiperiodic sign belongs to
the fermion translation and does not alter the gauge loop.

Fix a commuting flat field `H_theta` with constant links
`exp(i theta_mu sigma_3/N)`. Then

```
I_mu(H_theta)=cos(theta_mu).                                    (2)
```

On a regular local chart with `sin(theta_mu)!=0`, choose the inverse branch
of cosine containing `theta_mu` and put

```
theta_bar_mu(U)=branch_arccos(I_mu(U)).                          (3)
```

The branch is fixed by the chart, not chosen field by field. If relative
Weyl signs must be recorded across a larger chart, include the averaged mixed
invariants

```
J_mu_nu(U)=(1/(2N^4)) sum_x Re Tr[P_mu(x;U)P_nu(x;U)],           (4)
```

whose flat values are `cos(theta_mu+theta_nu)`. More explicitly, if one
angle `theta_nu` is regular, use `I_nu` for that angle. For every other
direction use `I_mu` when `sin(theta_mu)!=0`, and otherwise use `J_mu_nu`:
at a central `theta_mu`, `sin(theta_mu+theta_nu)=+/-sin(theta_nu)!=0`.
The resulting Jacobian is triangular with nonzero diagonal. The
inverse-function theorem therefore supplies all four local angles modulo the
one simultaneous Weyl action. If all four angles are central, the linkwise
central representative has the full global `SU(2)` stabilizer and the scalar
mark has no first variation; the cutoff below may also exclude that chart.
Only the local differential is used below.

Define the commuting flat comparator

```
H_av(U)_(x,mu)=exp(i theta_bar_mu(U) sigma_3/N).                 (5)
```

The choice of Cartan representative in (5) is immaterial to the scalar mark.

## 3. Exact differential

Write a link perturbation about `H_theta` as

```
U_(x,mu)(t)=exp(i t B_mu(x)) H_(x,mu).                           (6)
```

For its neutral component `B_mu^3(x) sigma_3`, direct differentiation of
the ordered loop and the sum over all base points gives

```
DI_mu(H_theta)[B]
 = -N sin(theta_mu) (1/N^4) sum_x B_mu^3(x).                    (7)
```

Each oriented link occurs in exactly `N` of the `N^4` based loops.
Differentiating (3) therefore gives

```
D theta_bar_mu(H_theta)[B]
 = N (1/N^4) sum_x B_mu^3(x).                                  (8)
```

For a constant perturbation, (8) returns `N` times the fine-link angle; the
comparator link in (5) consequently returns that fine-link angle. Thus
`DH_av` is the identity on constant flat-link perturbations.

Charged root perturbations have zero derivative in (7), because the trace of
a charged generator times a Cartan matrix vanishes. Nonzero Fourier momenta
have zero lattice average. Infinitesimal gauge-orbit directions vanish
because (1) is gauge invariant. Thus `DH_av` is precisely the neutral
zero-momentum flat extraction in the normalization appropriate to (5).

At a singular cosine chart one may use the mixed invariants (4) when their
Jacobian is regular. The first-variation statements here and in #615--#616
are asserted only on such smooth charts. Resonant or chart-transition fields
remain in the bounded bad-region mark; no global differentiability is
claimed.

## 4. Corrected bounded-mark gate

Let

```
f_av(U)=chi_thermal(Delta(theta_bar_0(U))) chi_chart(U),         (9)
```

where `0<=chi_thermal<=1` is supported where the temporal distance from
resonance is at least `h`, and the measurable translation- and
gauge-invariant `0<=chi_chart<=1` is supported inside one of the regular
invariant-coordinate charts above. Both `H_av` and `f_av` are gauge and
one-site-translation invariant. Chart transitions, including any excluded
fully central chart, therefore enter the bounded bad-region term `b_av`.
This can enlarge that still-uncontrolled term. On the support of `f_av` the
flat estimate of #613 still gives

```
f_av m_a(H_av)<=f_av/16.                                       (10)
```

Extend `H_av` outside the selected chart by any fixed measurable,
gauge- and translation-invariant flat value. This makes the discrepancy and
its conditional expectations global. The extension is immaterial wherever
`chi_chart=0`; the conditioning contains `f_av` and the chart data.

Use `H_av,f_av` in the exact origin-averaged law of #616. Equations (7)--(8)
verify, rather than assume, its comparator differential. Hence the bounded
discrepancy

```
z_av(U)=m_bar(U)-m_bar(H_av(U))                                 (11)
```

has

```
Dz_av(H_theta)=0                                                (12)
```

on every regular safe Cartan chart. The one-power decomposition, including
the discarded conditional mean, remains

```
d_0<=1/16+b_av+sqrt(v_av+q_av).                                 (13)
```

Here all expectations are in the exactly equivalent translated-origin top
law of #616. Exact and accidental kernels remain inside its bounded mark;
charged modes and all image multiplicities return in the quadratic
remainder. Equation (13) is still unproved under the unrestricted physical
law.

This repair averages the conjugacy invariant before taking the local inverse
branch. It is only a differential statement near a chosen flat toron; it does
not assert that a global local-Polyakov average tracks the infrared holonomy,
and it does not establish the L1/L2 inputs of active PR #600.

Replay:

```sh
python3 -I -B check_overlap_averaged_holonomy_comparator_dec17.py
```

The checker builds four-dimensional `SU(2)` Polyakov loops, verifies exact
gauge and translation invariance, checks the neutral constant response,
quadratic suppression of charged perturbations, and vanishing first response
for nonzero transverse momentum. It does not sample the interacting law.
