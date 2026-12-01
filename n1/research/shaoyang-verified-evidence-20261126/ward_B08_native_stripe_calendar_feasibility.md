# B08: native stripe-amplitude schedule and the actual Calendar geometry obstruction

Source-only audit. [October History.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/History.lean), blob `33365810cb4e12dac569e2e3b8d5436268614c0f`; [Probe.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/UVNext/COUPLING_RESET/Probe.lean), blob `98a5c59689607487a413f12133222c7ab923c599`; [Prices.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/UVNext/COUPLING_RESET/Prices.lean), blob `d0ee47a306a2a95a43f57cc84f0a0ce57b4ac603`; [Advance.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/UVNext/COUPLING_RESET/Advance.lean), blob `9a73e4525765300dcdcfdf6aa90e6d9fa0d756c6`; [Scale.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Lattice/Scale.lean), blob `4efad799c5afc57f59cda001d6708a6f88de80df`.

## Exact native amplitude is chosen from the output budget, not the varied bare beta

Use m as **level index** here; the bare mass remains a separate parameter. In History.lean 76–86, the output budget threshold is
$$
 P_m.\mathrm{threshold}=\widehat\beta_m^{-1/2}
       \exp[(\log\log\widehat\beta_m)^2].
$$
It is independent of changing the actual incoming Rep on its admissible shooting box. `Levels.budget` at 142–157 binds this threshold and the stage data. Probe.lean 55–109 exhibits one allowable **constructive stripe** at fundamental chord
$$
 h_m=t_iP_m.\mathrm{threshold},\quad
 i=J(m),\qquad
 t_i=\min\{\epsilon_{\rm reach},\;1/4,\;
            \mathrm{Clip}_i.\mathrm{direct}/[512(1+C_i)]\}>0,
$$
where (epsilon_{\rm reach}>0) is the group chord-reach witness and (C_i) comes from the **output** PathData bound (Stage.paths). The factor (1/4) ensures flag-free chords by the four-edge bound; the Clip/C factor ensures that the cubic/quartic terms cannot consume more than half of the direct plane term. This gives (ell\ge V_c\mathrm{Clip}_i.\mathrm{direct}\,h_m^2/4). It is a sufficient chosen amplitude from that proof, not a universal lower bound on h for every admissible field or a known numerical stage. Advance's `Usable` asks for flags-free V and the leg lower bound; it is not a command that all users must pick the constructive stripe. Prices.lean 46–73 purchases a stage sensor and delayed scalar comparison using that stage's positive constants; it does not give a uniform lower bound on (t_i) as i increases or an actual interacting surplus.

## Independent incompatible gates at 48→16

The exact indices cannot be exchanged: History.lean 88–92, `op m p : StepData (side m p) (side (m+1) p)`, uses (L=L_m) and (r=(J(m+1)+3)L_m) at the incoming patch. The output probe uses (J(m)) above. History.lean `Fits` 97–118 imposes the following **independent** requirements:
- **Line 109, output coarse side:** (100(\mathrm{coverSize}_m+1)\le n_m), with (mathrm{coverSize}=\lceil(\log\widehat\beta_m)^2\rceil). Delayed (widehat\beta_m>1) forces (n_m\ge200). A coarse side 16 fails regardless of the patch radius or damping.
- **Line 110, input fine side:** (100(r+1)\le n_{m+1}). With (J(m+1)\ge4,L=3), (r\ge21), requiring (n_{m+1}\ge2200). Fine side 48 fails independently of the coarse budget. With both sides divisible by four, the smallest side-three pair satisfying this *particular* size inequality at (r=21) is 2208→736; no actual admission of it is asserted. The real 144→48→16 witness is likewise not an actual native Calendar instance.

This does not invalidate #167's finite-volume Wilson–Majorana operator/source theorems. [#169 W6](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/6cc8edebc458bf817b5332e6231cea9f8f771eb0/n1/research/october_route_20261125/w6_two_parameter_shooting/README.md) proves a general conditional monotone reset on arbitrary parameter sets; **that abstract theorem does not itself assume the whole `Fits` record**. The actual native October application goes through History.lean 131–134 `Levels` (which contains `fits : clock.Fits`), Advance.lean 44–47 `In/target` and 157/175 `correct/advance`, plus the actual physical producer/admission in W6 I4. It is this identification with the original native calendar that fails for 48→16; no claim is made against a different geometry or redesigned history.

At fixed larger geometry the cover-size gate itself caps (log\widehat\beta_m\le\sqrt{n_m/100-1}); it caps the next incoming stage similarly if the full Calendar is required. Therefore sending (eta_W\to\infty) at fixed torus while holding h, r fixed is a valid analytic first-body result, but not an unbounded admitted calendar section with the source Conv band.

## Does the shrinking native amplitude beat the tied-noise cost?

Use the original first-body energy gap (Delta=(V_c h_m^2/2)/(G_J+8/\rho_-)) and make no output-reset identification. The sufficient condition for positivity of the audited Laplace lower bound is exactly
$$
 \beta_W h_m^2 >
 2(G_J+8/\rho_-)\big[L^4(48+6\log25920+4\log24+6\log\beta_W)
                      +2\rho_+(169r)^2\big] .
$$
This uses (V_f/V_c=L^4); the first term is not volume-independent if L varies. In an abstract fixed-profile family with positive fixed (t_i,
ho_-), (r,L) fixed and (eta_W\asymp\widehat\beta_m), the left side scales like
$$
 t_i^2\exp[2(\log\log\widehat\beta_m)^2],
$$
which eventually exceeds every fixed multiple of (log\beta_W). Thus the **h-schedule alone is not structurally too small**. The source Scale.lean 125–131 `scale_succ`/`Gentle` and the incoming Conv band make neighboring budgets asymptotically comparable if the positive-slope native schedule is actually admitted; they do not by themselves pay this contrast bound. In a deep actual history (J(m+1),L_m,r) vary, (t_i) may decrease, and the displayed (G_J L^4) cost grows at least as a fixed constant times ((J(m+1)+3)^8 L_m^8) for this conservative proof. `Gentle` only requires (log L_m=o(\mathrm{scale}_m)), not a cost comparison to ((\log\log\widehat\beta_m)^2). No source constraint found proves that this geometric loss and stage-dependent (t_i) are dominated. Conversely it does not force their failure for all choices: delays refer to fixed profile/roll costs and can in principle make the RHS cheaper relative to the monitor if actual admission and ratio hold. No actual worked non-N48 Wilson stage was found. The concrete next required item is one valid large-period native Calendar/StepData receipt with those actual values and a favorable inequality (then the native background/add residual still needs its own bound).
