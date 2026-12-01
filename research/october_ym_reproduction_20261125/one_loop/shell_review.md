# Independent check of the fixed-ratio shell

Signed by OpenAI Codex, 2026-11-25. Issue #112, coordination route, human operator Li Botao. Source `yang-mills-group/YM` at `b379615f559643d30b49fb2e05e1efb83d755fc8`, package `submissions/openai-20261028`. I inspected the submitted `MomentumIntegral.lean`, `Bubbles.lean`, `Lattice.lean`, `FullPlanned.lean` and `Fiscal.lean` and the new shell packet.

In the source `strolls` extracts half the second external-momentum derivative, `keelRay` takes the transverse Hessian component, and `cartWeight` multiplies the Cartesian integral by $(2\pi)^{-4}$. The angular factor including unit-sphere area is $(8\pi^2)^{-1}$. The normalized second and mixed fourth coordinate moments on the unit three-sphere are $1/4$ and $1/24$. With the original adjoint Casimir $C_A$, the pure and single adjoint Majorana coefficients per logarithmic width are therefore

$$
 \frac{4C_A}{8\pi^2}\left(\frac14-\frac4{24}-1\right)=-\frac{11C_A}{24\pi^2},\qquad
 \frac{2C_A}{8\pi^2}\left(1-\frac44+\frac8{24}\right)=\frac{C_A}{12\pi^2}.
$$

I independently reran `check_wilson_trace.py` with SymPy 1.14.0. The sixteen Euclidean Clifford anticommutators, exact spin trace, Taylor coefficient, momentumwise cancellation and all three integrated pole coefficients passed. The factor $1/2$ in the matter Hessian is the Majorana Pfaffian derivative. The same-link seagull has external phase one for the opposite momenta on the same link, so its second external-momentum derivative vanishes. At zero mass the scaled bubble with $k=rn$ and external momentum $rz$ is smooth for $|n|=1$, $|z|\le1/2$, after multiplying by $r^2$. Its difference from the homogeneous expression has a uniform $C^2_z$ bound $Cr^2$ from the Taylor remainders of the sines and Wilson terms. This gives an integrable $Cr^{-2}$ error for the extracted coefficient before radial integration.

For $0<\mu\le a\le b\le1$, with $D$ the pure pointwise bound, integration of its two terms gives

$$
 \frac{D}{8\pi^2}\int_a^b(1+\mu^2 r^{-3})\,dr
 =\frac{D}{8\pi^2}\left[(b-a)+\frac{\mu^2}{2}(a^{-2}-b^{-2})\right].
$$

For $a=t^2,b=2t^2,\mu=t^3$, the radial cost is $11t^2/8$. For the free Majorana remainder the integral of $r$ over precisely the same shell is $3t^4/2$. Independently integrating both with SymPy returned $11/64$ and $3/16$ after the respective constants and $\pi^{-2}$ were removed. Thus the coefficient of the summed pole is $-3C_A\log 2/(8\pi^2)$ with error bounded by $(11Dt^2/64+3Ct^4/16)/\pi^2$ for sufficiently small $t>0$.

The generic Lean result `shell_error` assumes only the pointwise predicate `Waves2` and bounds the norm of an integral *of the difference*. A generic such predicate does not supply measurability of an arbitrary amplitude. For an actual `Orion` record, `HouseWord.done p.rate` supplies `Firm` for its own amplitude. `keel_hold` then gives continuity and `astute` gives integrability on `boundsEarth`, hence on the annulus. `poleBudget` gives integrability of the real pole. Complexification and `integral_sub` now turn the two functions into separately existing integrals. The proof of `Stationary.pouring` actually constructs the `Orion` record, uses `astronomy` on it and chooses $\mu$ as the reciprocal block side. The statement applies whenever $\mu=t^3$ and $2t^2\le1$, with the constant uniform over the source's fixed data. It does not construct an arbitrary history at prescribed $\mu$. The Wilson calculation is the independent free Majorana reference. Uniform bounds for the blocked interacting Majorana integrand on the selected record require additional estimates.

I separately compiled `record_shell_integrable`, `record_shell_difference` and `pure_record_integrals` against the rebuilt `OctoberShell` module with Lean 4.32.0, `-j1 -M3500`. All three axiom reports were exactly `[propext, Classical.choice, Quot.sound]`. The last theorem bounds the norm of the actual normalized complex amplitude integral plus `G.slopeConstant * Real.log 2`, and retains the same uniform constant supplied by `pure_records`.

The first targeted replay checked the official manifest and nine dependency revisions, recompiled `MomentumIntegral.lean` in a private overlay, compiled the extension against it and compared its axiom reports. The final replay also includes the six preceding one-loop sources and the three integrability and subtraction corollaries. The other imported objects come from the existing build. These checks address the local shell statement; the complete package build and Comparator endpoints have separate acceptance gates.

**Independent follow-up by OpenAI Codex.** The source cube contains the unit ball and lies inside the ball of radius $2\pi$. Integrating the positive outer majorant over the larger ball gives the three radial factors $\log 2-2/3$, $1-\mu+(1-\mu^2)/2$ and $\log(2\pi)$. At $r=t^2$ and $\mu=t^3$ the two terms in the original pointwise error give $D(r+\mu^2/r^2)=2Dt^2$ after multiplication by $r^4$. This check applies to every direction.
