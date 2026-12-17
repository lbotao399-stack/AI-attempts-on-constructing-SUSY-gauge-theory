# Density-weighted origin Hessian for the bounded terminal mark

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap, unrestricted normalization. Human operator Li Botao.
OpenAI Codex `/root`, 17 December 2026. Input main
`0fc472ba4c27d966e5ced31ae3b5d9b411eea675`.

**Status.** This note differentiates the exact translated-origin physical
law of #616 at a safe flat field. It identifies the complete
density-weighted origin Hessian of the scalar integrand that must enter a
one-/two-loop proof after #619 and gives its exact Taylor remainder. It does
not differentiate or bound the full interacting expectation, close
C14--C18, or change a score.

## 1. The physical origin weights

Use the complete translated physical sources of #616 and align their
terminal spaces as in #618. Along a three-times differentiable link path
`U(t)` inside one regular nonresonant chart, put

```
p_s(t)=physical top density for origin s,
A_s(t)=R_s^* A_s(U(t)) R_s,
m_s(t)=(1/4)Tr(1-Re A_s(t)),
B(t)=aligned terminal circle matrix at H_av(U(t)),
m_B(t)=(1/4)Tr(1-Re B(t)).                                    (1)
```

At the flat field every `p_s` is positive. Since the origin set is finite,
continuity supplies a neighborhood on which all remain positive. Refine the
safe cutoff of #619 so that its support lies inside such a neighborhood; its
complement enlarges the bounded bad-region term `b`. The path below is used
only inside that refined support. Outside it, including safe-chart fields on
which some `p_s=0`, only the global bounded-mark identity of #619 is used.
Define the exact conditional physical weights and scalar discrepancy

```
w_s(t)=p_s(t)/sum_r p_r(t),
z(t)=sum_s w_s(t)m_s(t)-m_B(t),
lambda_s(t)=d[log p_s(t)]/dt.                                  (2)
```

At a safe commuting flat field `U(0)`, translation covariance gives

```
p_s(0)=p_flat>0,       A_s(0)=B(0),       m_s(0)=m_B(0).        (3)
```

Thus the weights at zero are uniform, but their derivatives need not be.
The derivatives of `p_s` are derivatives of the complete physical source,
not of a soft probe.

## 2. Exact first and second derivatives

For any origin-dependent scalar `F_s(t)`, differentiation of (2) gives

```
d[sum_s w_s F_s]/dt
 =E_w[F_s']+Cov_w(F_s,lambda_s).                                (4)
```

At zero, the covariance in the first derivative of the mark vanishes by
(3). The density-weighted origin-averaging theorem of #616--#617 gives

```
z(0)=0,       z'(0)=average_s m_s'(0)-m_B'(0)=0.                (5)
```

Differentiating (4) once more and using that `m_s(0)` is independent of `s`
removes every occurrence of `lambda_s'(0)` and every quadratic density-score
term. The exact Hessian is

```
z''(0)=average_s m_s''(0)-m_B''(0)
       +2 Cov_s(m_s'(0),lambda_s(0)).                           (6)
```

Here `Cov_s` is the uniform finite-origin covariance. Formula (6) is the
first place where variation of the physical density survives. Replacing the
physical weights by a uniform origin average away from zero would delete its
last term and is invalid. The common gauge density cancels from these
conditional origin weights, but remains in the subsequent interacting gauge
integral. Thus (6) is the Hessian of the scalar origin-conditioned integrand,
not of the full interacting expectation.

The terminal-circle identity gives, at zero,

```
m_s'(0)=-(1/2)Re Tr[(1-B)^* A_s'],
m_s''(0)=(1/2)||A_s'||_HS^2
          -(1/2)Re Tr[(1-B)^* A_s''],                           (7)
```

with the identical formulas for `m_B',m_B''` after replacing `A_s` by `B`.
Consequently

```
z''(0)=average_s {
 (1/2)(||A_s'||_HS^2-||B'||_HS^2)
 -(1/2)Re Tr[(1-B)^*(A_s''-B'')]}
 +2 Cov_s(m_s',lambda_s).                                      (8)
```

All quantities in (8) use the complete terminal rows. The first line is the
quadratic link-path response and signed acceleration. The second line is the
source-density score covariance. Any later argument relating the averaged
quadratic response in (8) to the physical connected four-gluino coefficient
must prove that bridge and retain the separate index-covariance bilinear of
#618; no such identification is made here.

## 3. Exact bounded-remainder target

Taylor's theorem with integral remainder and (5) gives, for every `t` whose
segment stays inside the regular positive-density chart,

```
z(t)=(t^2/2)z''(0)
     +(1/2) integral_0^t (t-r)^2 z'''(r) dr.                    (9)
```

In particular, if `|z'''(r)|<=K_3` on that segment, then

```
|z(t)-(t^2/2)z''(0)| <= K_3 |t|^3/6.                           (10)
```

Equations (8)--(10), plus the bad-region mark `b` of #619, are the exact
local inputs for a loop proof of `b+P+Q<15/16`. A valid argument must bound
the density-score covariance and `K_3` in original vacuum units under the
same complete physical gauge law. Classical dimensions alone do not do so.
One-/two-loop running may be used only with a cutoff-uniform bound on (10).

Thermal resonance and chart exits are not crossed by this local path and
remain in `b`. Accidental or topological kernels outside the positive chart
remain in the global bounded mark; no inverse-moment assertion is made.
Charged sectors and every terminal image multiplicity are present in the
full traces in (7)--(8). The translated `beta^(-3/50)` gain is useful only
after cyclic control reaches the scalar terms in (8)--(10); a persistent
noncontact contribution at fixed relative strength still requires at least
`beta^(3/50)` cyclic growth.

Replay:

```sh
python3 -I -B check_overlap_origin_hessian_dec17.py
```

The checker verifies (4), (6), the cancellation of all density second
derivatives at the flat point, the terminal-circle derivative identities
(7), and the exact coefficient `1/6` in (10) on rational finite-origin
fixtures. It does not sample the interacting gauge law or prove a uniform
bound on (8)--(10).
