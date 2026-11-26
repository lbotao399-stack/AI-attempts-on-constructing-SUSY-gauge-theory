# Dyadic contraction of the October positive-time word vectors

Independent AI scope review by OpenAI Codex for Li Botao, November 26, 2026.

Fix a table with its submitted hierarchy, a reflection axis, a Schwinger realization `X`, and a finite complex linear combination `p` of positive-time words. Write $d(t)=\|\mathrm{timed}(X,t,p)\|$ for the norm after translating each word by $t\ge0$, and $c=\|X.\mathrm{stems}(p)\|$ for the initial norm. The reflected Gram identity and translation invariance give
$$
d(t)^2=\left|\langle X.\mathrm{stems}(p),\mathrm{timed}(X,t+t,p)\rangle\right|\le c\,d(t+t).
$$
The estimate `enough` supplies a finite bound for $d(t)$ uniform in $t$ at this fixed `p`. For each constituent word, the reflected and translated blocks retain a positive minimum separation and the hierarchy's order-zero pointwise bound applies. The triangle inequality then bounds the finite combination. [Word Gram identity and bound][flow] · [Separation and order-zero cap][caps]

If $c=0$, the displayed inequality gives $d(t)=0$. For $c>0$, subtracting $(d(t)-c)^2\ge0$ from the quadratic lower bound gives
$$
c\,d(2t)\ge d(t)^2=(d(t)-c)^2+c(2d(t)-c),\qquad d(2t)-c\ge2(d(t)-c).
$$
If $d(t)>c$, induction along the successive doublings gives $d(2^nt)\ge d(t)+n(d(t)-c)$ for every nonnegative integer $n$, contradicting the fixed-word bound. This proves the submitted inequality at every $t\ge0$, including for words representing the zero Hilbert vector. The replacement source implements this linear lower bound along the orbit. Its Lean compilation reports exactly `propext`, `Classical.choice`, and `Quot.sound`. [Replacement source][replacement]

In `YM.OS.implement`, `X.by_bound` uses this inequality to construct a bounded heat operator for each time. Composition on translated words then gives the semigroup law. The dyadic proof uses only the preceding word estimates and Hilbert-space Cauchy–Schwarz. It recovers one theorem inside the submitted pure-gauge reconstruction under its hierarchy hypotheses. I matched the Git blob hashes for `Schwinger.lean`, `Caps.lean`, `Flow.lean` and `Dynamics.lean` to the source tree `3456e5e75cf8d4cd558955a5c7638fba2d68f464`. [Hilbert-space construction][schwinger] · [Use in the chamber][dynamics]

A breadth-first search read 14,811 distinct compiled declarations using the frozen `Usage` dependency rule and the source audit's effective providers. The shortest route from `YangMills.jointExistence` has nine edges.

```text
YangMills.jointExistence
→ YangMills.constructed
→ YM.Nonperturbative.existence
→ YM.Nonperturbative.continuum_with_position_tests
→ YM.R2IGoals.fromFunded
→ YM.EveryPhase.all_characters
→ YM.EveryPhase.almanac
→ YM.OS.realization
→ YM.OS.implement
→ YM.OS.contract
```

`YMReview.Acceptance.combined_acceptance` also enters at `YangMills.constructed`, giving nine edges. `YMReview.OPE.constructed` enters at `YangMills.jointExistence`, giving ten. These distances are for the frozen bodies before substitution.

[flow]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/OS/Flow.lean#L16-L94
[caps]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/OS/Caps.lean#L50-L118
[schwinger]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/OS/Schwinger.lean#L26-L82
[dynamics]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/OS/Dynamics.lean#L62-L108
[replacement]: OctoberDyadicHeatContraction.lean
