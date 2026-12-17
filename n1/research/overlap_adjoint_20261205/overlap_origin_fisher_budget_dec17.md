# Relative-origin Fisher budget for the terminal-mark Hessian

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap, unrestricted normalization. Human operator Li Botao.
OpenAI Codex `/root`, 17 December 2026. Input main
`fea80011ac8205efcbddd00eeee0e217fccb9e52`.

**Status.** This note bounds the physical density-score covariance exposed in
#620 by an exact relative-origin Fisher curvature and complete terminal
response norms. It is a local scalar supplier for a future one-/two-loop
estimate, not a uniform interacting bound. It closes no C14--C18 gate and
changes no score.

## 1. Relative-origin Fisher curvature

Use the positive-density flat neighborhood and notation of #620. At the flat
point all translated physical top densities have the same value `p_flat`.
Write

```
lambda_s=(log p_s)'(0),
p_bar(t)=|S|^(-1) sum_s p_s(t),
I_orig=Var_s(lambda_s).                                        (1)
```

Direct differentiation at zero gives the exact curvature gap

```
I_orig=(log p_bar)''(0)-average_s (log p_s)''(0) >=0.           (2)
```

All `p_s''` terms cancel in (2). If the same positive differentiable factor
`g(t)` multiplies every origin density, then both terms on the right acquire
`(log g)''` and (2) is unchanged. Equivalently every `lambda_s` receives the
same additive score and its variance is unchanged. Thus `I_orig` measures
only relative translated-source sensitivity. The common gauge density is
not discarded: it cancels from (2) but remains in the later interacting
integral of the scalar supplier.

## 2. A direct upper bound for the Hessian

Let all derivatives below be evaluated at the safe flat field and put

```
R=average_s ||A_s'||_HS^2,
C=||average_s A_s''-B''||_HS.                                  (3)
```

The safe flat estimate `m(B)<=1/16` gives `||1-B||_HS<=1/2`.
From the terminal-circle derivative in #620,

```
|m_s'| <= (1/4)||A_s'||_HS,
Var_s(m_s') <= R/16.                                           (4)
```

Cauchy--Schwarz therefore controls the complete physical score covariance:

```
2 Cov_s(m_s',lambda_s) <= (1/2)sqrt(R I_orig).                 (5)
```

Substitution in the exact Hessian (8) of #620 yields

```
z''(0) <= -(1/2)Re Tr[(1-B)^*(average_s A_s''-B'')]
          +(1/2)(R-||B'||_HS^2)
          +(1/2)sqrt(R I_orig),                                (6)
```

and hence the sign-free sufficient bound

```
z''(0) <= (1/2)R+(1/4)C+(1/2)sqrt(R I_orig).                  (7)
```

For every `eta>0`, the last term can instead be bounded by

```
(1/2)sqrt(R I_orig) <= (eta/4)R+(1/(4 eta))I_orig.             (8)
```

Equations (7)--(8) reduce the safe flat-point origin-conditioned scalar
Hessian to three explicit complete-source quantities: terminal velocity
energy `R`, terminal acceleration mismatch `C`, and relative-origin Fisher
curvature `I_orig`. No terminal rank is inserted beyond the full
Hilbert--Schmidt traces already present in the physical mark.

## 3. Interface with the normalization margin

Together with #620,

```
z(t) <= (t^2/2){(1/2)R+(1/4)C+(1/2)sqrt(R I_orig)}
       +K_3 |t|^3/6                                            (9)
```

whenever the path stays in the refined safe positive-density region and
`|z'''|<=K_3`. A proof of the #619 margin must integrate (9) against the
common physical gauge density, control the enlarged bad-region mark, and
show a cutoff-uniform strict margin. This note proves none of those three
estimates. In particular, (2) does not bound `I_orig`; it only identifies an
exact nonnegative curvature whose uniform control is one required supplier
alongside uniform bounds on `R`, `C`, `K_3`, and the enlarged bad-region
mark.

Thermal resonance, chart exits, and individual zero-density origins remain
in the enlarged bad-region treatment of #620. Exact and accidental terminal
kernels use the global bounded mark of #619. Charged sectors and all image
multiplicities occur in `R`, `C`, and the complete physical top densities
`p_s` defining `I_orig`. A bridge from these link-path responses to connected
chiral quartics still requires a separate proof retaining the
index-covariance bilinear. The extensive clipped-pressure error does not
bound any individual term in (7). The translated `beta^(-3/50)` gain helps
only after cyclic control reaches their scalar sum; a persistent noncontact
term at fixed relative strength still needs at least `beta^(3/50)` cyclic
growth.

Replay:

```sh
python3 -I -B check_overlap_origin_fisher_budget_dec17.py
```

The checker verifies (2), invariance under a common density factor, (4)--(8),
and a finite rational circle-response fixture. It does not sample the
interacting gauge law or prove a uniform estimate in (7)--(9).
