# Local counts and the unresolved physical mean

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.1 at C18 and D01. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Task overlap-adjoint-20261205. Input main
**34cafef8b2bebf4468def1b1f4745e7511e48161**.
Output [adjoint overlap](./). Map 1.11.0, ledger
**5a50479e5a97341fbc6fd2fd20b554196b3eae2d**,
assessment **d67d3b566d1d7943d558abfc2741ea84d8853b8b**.
All previous results below refer to this main.

## 1. Physical criterion

Use [physical means §§2–3](../../milestones/spectral_sources_1_11.md),
[the full thermal law (1)](overlap_thermal_probe_target_dec24.md)
and the [November half normalization, lines 14–64](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L14-L64)
at blob **87963f7dd352d0ef4ef29b075298251b2d95ad86**.
Keep periodic links and space spin, antiperiodic time spin,
the original collar, $N=32\cdot3^i$, $V=N^4$, $\beta=4/g^2$
with $\beta/\log N$ in a compact positive interval and
$\ell=1+\log\beta$. With the Hermitian Wilson kernel $H$,
spin chirality $\Gamma$ and charge $C$, retain
$$
 D=(1+\Gamma\operatorname{sign}H)/2,\quad D_m=m+(1-m)D,\quad
 p_m=\operatorname{Pf}(CD_m)=|\det D_m|^{1/2},\qquad
 d\mathbb P_m=p_m\,d\mu_\beta/Z_m,\quad Z_m=\int p_m\,d\mu_\beta .
$$
Here $d\mu_\beta$ includes the smooth gauge weight times product
probability Haar. The pure probability is $\mathbb P_{\rm g}=
d\mu_\beta/Z_{\rm g}$, $Z_{\rm g}=\int d\mu_\beta$.

At the [physical spacing and volumes](overlap_thermal_rows_target_dec23.md)
and $a/\sqrt\ell\le m\le a$ the missing estimate in
[descent (1)](overlap_thermal_probe_descent_dec24.md), blob
**8c0feeb4815a0afa761d90863f6aa5916f72fa08**, is decay of
$\mathcal X_u(t)$ in [positive (1)–(6)](overlap_thermal_probe_positive_dec24.md).
For $t=m/\sqrt{1-m^2}$ and $B_t=t^2/(D^\dagger D+t^2)$,
a sufficient test is
$$
 \frac1V\mathbb E_m\operatorname{Tr} B_t\le C\beta^{-4-\epsilon},
                         \qquad\epsilon>0.                          \tag{1}
$$
Indeed for a unit-bounded deterministic profile the descending
column on a width-$u$ cell has norm at most one and is supported
on that cell. By positivity its quadratic reading is bounded by
the trace on the cell. Translation gives a factor $u^4/V$ after
expectation. Take the least ternary $u\ge\beta^{1+\epsilon/8}$.
Then $\mathcal X_u(t)\le C\beta^{-\epsilon/2}$ and descent costs
$C(\ell\beta^{-\epsilon/16}+\beta^{-1/5})$. This would suffice
for all ordinary multiplicities and contacts. A direct estimate
on the actual columns may be stronger than this use of rank.

## 2. First intermediate estimate

[Physical pressure (2)](overlap_scale_pressure_dec22.md) and
[the associated count](overlap_scale_sources_dec22.md) still
fall short of (1). The [uniform change of law (1)](overlap_corner_pressure_dec19.md),
blob **c803fd944a22911d4191ad468db5e5b9b25425d4**, has error
$\ell^{33}\beta^{-3/2}$ per site. In the
[translated tails (3)](overlap_path_law_dec20.md) this gives a
fourth-power error $\ell^{33}\beta^{-5/2}$ before further logs.

Test an error at most $C\ell^C\beta^{-17/10}$ in the uniform
change of law for $0\le m\le1$. The corresponding fourth-power
error would be $C\ell^C\beta^{-27/10}$. Seek a trace bound on
arbitrary field-selected unions of cubes, a third-order
calculation in local frames, and control of the tilt and
normalization with the unrestricted gauge integral. Use distinct
technical and scope review. Neither the pure estimate nor a
spectral count at this intermediate scale settles (1).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
