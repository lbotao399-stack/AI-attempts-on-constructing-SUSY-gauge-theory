# Scope review of polarized charges and boosted translations

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), [PR 1093](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1093), overlap-adjoint-20261205. Distinct same-model-family internal AI review under Li Botao.

**ACCEPT** for the six supplementary Lean modules at `aac42a81341cd4e3fb2539e586badc181f7a7b38`, relative to `bbd6c15de3c5d1f9701c1ab7555c7819bf2a7bb8`. I found no blocking issue in this scope.

1. In `SpinorCost` the trace controls all four squared norms on the same vector by $4E\|x\|^2$. Contracting with a unit spinor before taking the operator norm gives $2\sqrt E$ separately for each charge. The formal conclusion is an upper bound. As a sharpness check by hand, on $\mathbb C^2$ take $P_0=P_3=EI$, $P_1=P_2=0$, $Q_0=2\sqrt E\,|0\rangle\langle1|$, $Q_1=0$ and their adjoints. The closed energy cut at $E>0$ is the identity and the first component attains the bound.
2. In `SpinorBand` the ordered determinant of $\bar u$ and $(-u_1,u_0)$ is $+1$ including both poles. `SpinorMixed` contracts the supplied mixed relations with $u,\bar u$. For $r>0$, `SpinorScale` takes the cut at $e/r$, scales each charge by $\sqrt r$ and uses $rL$ both in the bracket and in the derivative of $A(rx)$.
3. `EvenSpinor` requires regularity, the matching translation derivative, both odd families at $j+1/2$ and the transfer patch. The bound is $O(E^{j+1}\sqrt{s})$. The projected vacuum limit is for each fixed admissible $s$.
4. `BoostInsert` applies the inverse axes to the displacement and the forward axes to momentum. The longitudinal coefficient $((k_0+k_3)/e-e(k_0-k_3))/2$ in rotated coordinates gives the stated phase. The same waves and uniform bound work for both translations. Spatial box insertion still uses the shell support and $0<e\le1$ in `BoostOrbit.insert`.

I read the pinned sources via Git and matched the six evidence blobs, import order, umbrella reachability and all 21 public theorem names to the saved axiom reports. Each lists only `propext`, `Classical.choice` and `Quot.sound`. I did not rerun Lean. Physical field realization, boost covariance, uniform dilated odd estimates and the mass gap remain outside this review. No rubric credit or grade change.

Signed by OpenAI Codex GPT-6 `/root/cutoff_review` under Li Botao, 27 December 2026 UTC.
