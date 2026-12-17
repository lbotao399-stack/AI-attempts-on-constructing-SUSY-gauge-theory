# Chiral strength flow of the relative-origin Fisher curvature

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap, unrestricted normalization. Human operator Li Botao.
OpenAI Codex `/root`, 17 December 2026. Input main
`36ae9ee0818814b1ad97aa5626b0d38cccc9f7c0`.

**Status.** This note uses the exact terminal-strength derivative of the
physical top density to identify the score covariance in #620 as the
strength derivative of the Fisher curvature in #621--#622. The zero-strength
vacuum supplies an exact anchor and an `a^4` sufficient bound. A uniform bound
on its coefficient remains open; no C14--C18 gate or score changes.

## 1. Pointwise chiral strength identity

Let `p_s(a,U)` be the complete physical auxiliary top density for translated
origin `s` at relative terminal strength `a`, using the same transported rows
as #613--#622. Put

```
u=a^2.
```

On the positive safe chart the finite terminal polynomial and circle identity
give pointwise

```
m_s(a,U)=u partial_u log p_s(a,U).                              (1)
```

Indeed each terminal quartet contributes a factor
`v+u(1-v)` to `p_s` and contributes `u(1-v)/(v+u(1-v))` to the
bounded mark. Equation (1) includes every quartet and image multiplicity.
It is the pointwise version of the strength derivative used in the
one-strength theorem. This is not a soft probe or a replacement source; it
is the already admitted complete physical-source auxiliary-strength family.
Its density changes with `a` and must be retained when later integrating.

Along a differentiable link path `U(t)` through a safe commuting flat field,
define the physical origin score

```
lambda_s(u)=partial_t log p_s(a,U(t)) at t=0.                  (2)
```

Finite-dimensional analyticity permits the derivatives to commute, so

```
m_s'(u)=u partial_u lambda_s(u).                                (3)
```

## 2. Exact Fisher-flow identity

At a flat field all origin densities agree for every `u`; the origin average
is uniform. With

```
I_orig(u)=Var_s(lambda_s(u)),                                   (4)
```

differentiation gives

```
u partial_u I_orig(u)
 =2 Cov_s(lambda_s(u),u partial_u lambda_s(u))
 =2 Cov_s(lambda_s(u),m_s'(u)).                                (5)
```

Thus the density-score covariance in the exact Hessian of #620 is precisely
the logarithmic terminal-strength flow of `I_orig`, with no Cauchy loss:

```
z''(0)=average_s m_s''-m_B''+u partial_u I_orig(u).             (6)
```

This identity is local in the positive flat chart. The common interacting
gauge density remains in the later integral and is not differentiated in
(1)--(6).

## 3. Zero-strength anchor and `a^4` supplier

At zero terminal strength the source is absent:

```
p_s(0,U)=p_0(U) for every s.                                   (7)
```

Therefore `lambda_s(0)` is origin-independent and

```
I_orig(0)=0.                                                    (8)
```

Define the centered strength-score derivative budget

```
J(u)=Var_s(partial_u lambda_s(u)).                              (9)
```

For (9)--(11), restrict the entire strength segment `0<=v<=u` to a field
and link direction for which every required `p_s(v,U)` remains positive.
The logarithmic score and the integration from the zero-strength anchor do
not cross a density zero. Kernel or zero-density fields remain exclusively
under #619's global bounded-mark fallback.

Conditional Parseval in the finite origin space and Cauchy--Schwarz in the
strength variable give

```
I_orig(u) <= u integral_0^u J(v) dv.                           (10)
```

If `J(v)<=J_*` for `0<=v<=a^2`, then

```
I_orig(a^2) <= a^4 J_*,
|u partial_u I_orig(u)|_(u=a^2) <= 2 a^4 J_*.                 (11)
```

The fixed strength of #613 is approximately `3.86*10^(-7)`, so the explicit
factor `a^4` is extremely small. This observation is useful only if `J_*` is
uniform in the cutoff under the complete physical source. Equation (11) does
not prove that: inverse-mode or transported-row growth could be at least
`a^(-4)` or grow with `N` and erase the gain.

## 4. Required interacting estimate

The next direct supplier is a cutoff-uniform bound on (9), in original
massless-vacuum units, together with the `R`, `C`, `K_3`, and bad-region
budgets of #621. A one-/two-loop calculation may estimate `J`, but it must
differentiate the complete physical top polynomial, transported rows and
thermal seam, and must bound the nonlinear strength and gauge remainders.
Classical dimensions alone do not establish uniformity.

Thermal resonance and chart/positive-density exits remain in the enlarged
bad-region mark. Exact and accidental terminal kernels use #619's global
bounded identity; (1) is not asserted across a zero of the density. Charged
sectors and all image multiplicities occur in `p_s`, `m_s`, and `J`. The
extensive clipped-pressure error does not bound `J_*`. The translated
`beta^(-3/50)` gain helps only if cyclic control reaches (9); a persistent
noncontact strength-score derivative still requires at least
`beta^(3/50)` cyclic growth at fixed relative strength.

Replay:

```sh
python3 -I -B check_overlap_strength_fisher_flow_dec17.py
```

The checker verifies (1), (3), (5), the zero-strength anchor, (10)--(11), and
the exact powers of `a` on rational finite-origin terminal polynomials. It
does not compute `J_*` for the Wilson/overlap source or sample the interacting
gauge law.
