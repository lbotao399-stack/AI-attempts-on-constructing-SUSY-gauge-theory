# The absolute one-loop estimate at a real regulator

In the October transverse determinant coefficient at regulator $0<\mu\le1$, $A$ bounds the integrand in modulus by $A/(|k|+\mu)^4$ on the momentum cube $(-\pi,\pi]^4$. On the shell $\mu<|k|\le1$, $D$ bounds its difference from the homogeneous pole by $D/|k|^3+D\mu^2/|k|^6$. The angular integral of the pole contributes $-G.\mathrm{slopeConstant}\log(1/\mu)$, with the source's normalization $\mathrm{cartWeight}=(2\pi)^{-4}$. [Angular integral](OctoberMomentumShell.lean) · [Published absolute estimate](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Next/STATIONARY/OneLoop/MomentumIntegral.lean#L344-L350)

Inside $|k|\le\mu$ the integrated majorant can be evaluated exactly. Substituting $u=1+|k|/\mu$ gives

$$
\begin{aligned}
\int_{|k|\le\mu}\frac{d^4 k}{(|k|+\mu)^4}
&=2\pi^2\int_1^2\frac{(u-1)^3}{u^4}\,du\\
&=2\pi^2\left[\log u+\frac3u-\frac{3}{2u^2}+\frac{1}{3u^3}\right]_1^2
=2\pi^2\left(\log 2-\frac23\right).
\end{aligned}
$$

The shell remainder integrates to at most $D\pi^2[2(1-\mu)+(1-\mu^2)]$. Outside the unit ball the integrand is bounded by $A/(1+\mu)^4$. The cube has volume $(2\pi)^4$ and the unit four-ball has volume $\pi^2/2$. For the source two-leg kernel $F$ and color $i$, $\mathrm{alphaPay}(i,\mathrm{profitable}(F))$ denotes the infinite-volume transverse coefficient. The three regions give

$$
\begin{aligned}
&\left|\mathrm{alphaPay}(i,\mathrm{profitable}(F))
  +G.\mathrm{slopeConstant}\log(1/\mu)\right|\\
&\quad\le\frac1{(2\pi)^4}\left[
2\pi^2\!\left(\log2-\frac23\right)A+
\frac{(2\pi)^4-\pi^2/2}{(1+\mu)^4}A+
\pi^2\bigl(2(1-\mu)+1-\mu^2\bigr)D\right].
\end{aligned}
$$

Here $F$ obeys the October analyticity and finite-strip bound in both momentum arguments. Replacing each region's bound by the larger constant in the original $\mathrm{costZone}(A,D)$ recovers the published proposition with its original hypotheses. [Exact inner integral](OctoberRadialCore.lean) · [Cube volume](OctoberOuterVolume.lean) · [Three-region proof and original proposition](OctoberAbsoluteIntegral.lean)

The Lean kernel accepted the replacement of the published absolute estimate under its original name. Its dependency graph contained 450 project declarations and 2,277 external declarations. In the 23-replacement dependency graph, 12 of the 19 public and committee roots use this integral proof. Eleven also reach it along a route that bypasses the two versions of the pouring theorem. [One-body kernel check](stationary_replay.json) · [Exact dependency paths](absolute_integral_ancestry/README.md)
