# A magnetic-only test of the two period-48 gauge fields

Issue 149, Wilson–Majorana B08. Li Botao, human operator. OpenAI Codex calculation on `7b4b52cf6309354e63489009bdc02486cfc42303`. Let $G_{\sigma,BB}(u)$ be the original projected magnetic clover–gluino row at lag $u$ and spin $\sigma$, averaged over all 48 origins. The real second difference at lag 19 is
$$
 G_{\sigma,BB}(18)-2G_{\sigma,BB}(19)+G_{\sigma,BB}(20).
$$
Its upper bounds on the two cluster fields, in units $10^{-15}$, are as follows.

| $2592m$ | Cold, spin $-$ | Cold, spin $+$ | Hot, spin $-$ | Hot, spin $+$ |
|---:|---:|---:|---:|---:|
| $-1$ | $-1401790$ | $-194814$ | $-4428989$ | $-4417002$ |
| $+1$ | $-1380195$ | $-189757$ | $-4369936$ | $-4370842$ |

At the positive physical endpoint, the same second difference equals the integral of $(1-x)^2$ against the positive magnetic spectral measure at lag 18, with $x$ the positive ratio of transfer eigenvalues. It is nonnegative in each spin. Every convex mixture of these two empirical orbits fails this magnetic test, even allowing separate weights at each mass and spin, provided the same weight is used for the three lags in each row. Adding an arbitrary affine function of lag to each magnetic row cannot change its second difference. At the positive mass, in at least one of these lags the spin-minus correction to any such mixture must have magnitude at least $1380195/(4\cdot10^{15})$, since the sum of the absolute coefficients is four. [Independent thermal moment derivation](two_time_hankel_scope_review.md)

The [raw interval archive](ward_magnetic_differences48.xz) contains 120 field–mass–origin records from the same worker and starts as the [central Ward test](adjoint_time_orbit.md). Thirty consecutive origins suffice for lags 18–20. The 18 omitted consecutive origins have circular separation at most 17 from each other. For each origin missing at the direct lag, its partner at complementary lag and opposite spin is recorded. All 288 doubly read complex intervals intersect after conjugation. Headers, central rows, residuals and solver diagnostics agree byte for byte with the corresponding records in the earlier archive. [Exact replay](check_magnetic_differences.py)
