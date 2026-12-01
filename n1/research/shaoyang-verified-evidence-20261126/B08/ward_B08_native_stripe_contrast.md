# B08: the native October stripe probe on the actual first N48 body

Authenticated October revision `b379615f559643d30b49fb2e05e1efb83d755fc8`: [Probe.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/UVNext/COUPLING_RESET/Probe.lean), blob `98a5c59689607487a413f12133222c7ab923c599`; Reset.lean blob `10a78f31179f31f9bc9934c60a21b2259ebe59db`; [Advance.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/UVNext/COUPLING_RESET/Advance.lean#L45-L90), blob `9a73e4525765300dcdcfdf6aa90e6d9fa0d756c6`. This is the native convention used in [SUSY W6 #169](ward_B08_PR169_native_reset_audit.md), not a suggested alternative.

## Exact named probe and native sourced anchor

Use `stripe u he` with direction 0 links u on even x1 and identity elsewhere. For even side 16 this changes exactly 32,768 links, and all 65,536 plaquettes of orientation (0,1) become u or u^{-1}; all other plaquettes stay identity. For nontrivial fundamental SU(2) choose (u=aI+bA), (A^2=-I), (a=1-h^2/2), (b=h\sqrt{1-h^2/4}), (h=\mathrm{chord}(u)>0). The source's normalized Frobenius chord equals fundamental operator chord on SU(2): ((u-I)^\dagger(u-I)=h^2I). Thus the original compact Wilson (S_g) on this probe is exactly (16^4h^2/2), which is **not** automatically the October kinetic leg.

The actual `sensor` uses (h=tP.\mathrm{threshold}) with (t=\min(\epsilon_{\rm reach},1/4,\mathrm{Clip.direct}/(512(1+C)))) and (P=\mathrm{BudgetPoint}). It proves flags empty and (ell=\mathrm{kinetic}(D,\mathrm{Clip},P,V)\ge16^4\mathrm{Clip.direct}\,h^2/4) for the specified PathData bounds. Therefore the pattern is real and named, but its amplitude h and leg have no numerical value without the committed actual P, path C/caps and Clip. Neither the Wilson energy nor an arbitrary unit stripe supplies them. Native base (b(x)=(Qx).\beta+B.\mathrm{kin}.\alpha\,N\,m) comes from `Advance.predictor`, with the actual oriented alpha. `Income` requires its surplus against the real two-probe contrast and all background path channels, and separate slow/add bounds on the same trial window. `Remainder` separately supplies shape/forced/next-stage data; two matched tests alone are not an evaluator identity.

## Original positive first-body exact contrast, all tags retained

At the original bare N48→16 Eq. (36) first step, with its first Pfaffian scalar in the density and fixed physical incoming ((\beta,m)), the earlier [positive-body argument](ward_B08_n48_stepdata_axis_response.md) yields (H(I)>0). Use the same actual StepData tilted fine/tag probability (mu_I) associated with H(I), not Haar or an independent link model. Let J be the deformed bonds (count (M=32768)), (k=\beta_{\rm noise}\mathrm{penalty}), (Q_e) the actual tagged gauge prediction, and (X_e=\tau(Q_e^{-1}),Y_e=\tau(AQ_e^{-1})), (\tau=\Re\operatorname{tr}_2/2). From the exact normalized noise likelihood the native contrast is
$$
 C=\log H(I)-\log H(V)
   =-\log E_{\mu_I}\exp\!\left\{k\sum_{e\in J}
       \left(-\frac{h^2}2X_e+bY_e\right)\right\}.
$$
This includes all predictor and tag effects through the **single shared** (mu_I); no re-selection at the stripe. The exponent W has (|W|\le kMh) from the unchanged fundamental chord. Hence (|C|\le kMh), and if a true same-law weighted predictor moment (E_I W) is supplied, a rigorous two-sided improvement is
$$
 -E_I W-\frac{(kMh)^2}{2}\le C\le-E_I W.
$$
Indeed the first derivative at zero of the log moment generating function is (E_I W), and its second derivative is the variance under its bounded positive tilt, at most ((kMh)^2); integrate from 0 to 1. Without actual correlation estimates this error grows quadratically in M at fixed k and h; without independently proved symmetry one must not discard the (bY_e) term. This does not prove a positive leg-normalized reset gain or a signed residual on either face: leg scales quadratically in h while the unconditional contrast bound is linear.

The shortest missing actual record is the stage P/Clip/path/alpha, fixed source-normalized N48 input and actual StepData, numerical ((\beta,m)) face interval and its source matching to that same W6 history, then outward C together with `background` and `add` at target trial correction. Even the bare first-body positivity does not certify `Income` or shape of an actual next-stage signed history. No beta anchor value, reset sign, terminal bracket, or official score is asserted.


The contrast sign cannot be inferred from the chord/leg alone. Conditional on all stripe predictions equal to \(I\), \(W=-kMh^2/2\); with each equal to \(A\), \(W=kbM>0\) for \(0<h<2,\ k>0\). These are pointwise possibilities in the formula, not a claim that either is the actual posterior. More sharply the exact error is \(\log E e^W-EW=\int_0^1(1-v)\operatorname{Var}_v(W)\,dv\); a useful supplier is the true tilted covariance sum of the link observable on this same marked history. This does not replace that sum with independence or discarded orientation.
