# Four retained directions and the residual energy of a centered word

[Lean entry](SeaTrim/Result.lean) · [Proof](PROOF.md) · [Application and limitations](SOURCES.md) · [Verification](REPLAY.md)

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305). Adjoint overlap D01.2, supplemental result. Operator Shaoyang Guo (guoshaoyang-pku), assisted by GPT-6.3 Astra. 31 December 2026.

For a six-slot word the price beyond the two-pair estimate can be reduced to **one weighted residual after retaining four directions**. This allows arbitrarily many low modes. The quantitative input concerns the part of the frame that those four directions miss. The result includes the signed value at zero mass and the total variation down to zero.

## Statement

Use the [same finite regulator and centered insertion](../overlap_d01_centered_congruence_20261231/README.md). The distinct height projections are $E_c$, the gauge density is $g$, and $p_t$ is the positive-mass vacuum. Put $K_t=(D+t(1-D))^{-1}(1-D)$ for the overlap operator $D$. Fix $0<t\le1$, frame rows $F_i$, and $d=s+2$ pairs. At each original history set

$$
w_c=\frac{\sqrt{1-c^2}}{\sqrt{c^2+t^2(1-c^2)}},\qquad
T(F)=\sum_{c,i} w_c\|F_i E_c\|^2,\qquad
E=g p_t\sum_i\|F_i K_t\|^2 .
$$

Each of the $2d$ input rows is a synthesis of the frame with coefficient square sum at most one. The rows and a signed complex coefficient of modulus at most one can depend jointly on the history and the entire ordered list of height labels. Keep these choices fixed over $[0,t]$. Use the complete signed word at each list, with the original order and contacts. Write $Y(m)$ for its integral after summing all lists with the gauge factor. The integral uses the same history measure $\mu$ at every mass. Assume the readings are strongly measurable up to null sets for each fixed mass.

On a common conull set suppose $\sum_i\|F_i\|^2\le D_*$ and split $F=H+R$ so that

* the rows $H_i E_c$ together span at most four complex directions,
* $H_i E_c$ and $R_i E_c$ are orthogonal for each $i,c$.

Set $B=T(R)$. Assume an integrable scalar $A$ dominates $E B^s$ and $\int A\,d\mu\le M Z_t$, with the original vacuum $Z_t$. The [precise hypothesis](SeaTrim/Joint.lean) permits the split to be chosen separately at each history. Only the majorant and the actual readings need measurability.

For every $\alpha>0$ put

$$
L_s(\alpha)=\frac{(1+\alpha)^{s+2}}{\alpha^2},\qquad
N_s=L_s(\alpha)(2s+3)!!D_* M.
$$

Then the [fixed and moving estimates](SeaTrim/Measured.lean) give

$$
\sup_{0\le m\le t}|Y(m)/Z_t|\le N_s,\qquad
\operatorname{Var}_{[0,t]}(Y/Z_t)\le (5+2s)N_s .
$$

If $M\ge0$ and $Z_t\le Q Z_0$, replace the divisor by $Z_m$ and the two bounds by $Q N_s$ and $(6+2s)Q N_s$. The conclusions include the unchanged roster, when $Y$ is literally the unprojected occupied word on the transformed rows. For $s>0$ choose $\alpha=2/s$. The [charge](SeaTrim/Parameters.lean) is at most $e^2(s+2)^2/4$. At six slots, $s=1$ and the [literal bound](SeaTrim/Result.lean) is $405 D_* M/4$, with variation at most seven times this bound.

## How to test the hypothesis

One can use any orthogonal projector $Q_4$ of complex rank at most four commuting with every $E_c$. The [split](SeaTrim/Complement.lean) uses $H_i=F_iQ_4$ and $R_i=F_i(1-Q_4)$. A repeated height can be split internally. If $B\le B_0$ almost surely, the original signed singleton receipts $\int E\,d\mu\le PZ_t$ give $M=P B_0^s$.

More generally fix $t\le b$ and a measurable exception set $S$. It suffices to find such a projector outside $S$ with

$$
\sum_{c<b,i}\|F_i(1-Q_4)E_c\|^2\le (t/b)D_* .
$$

With the original uniform frame cap and singleton receipts, assume

$$
\int_S E\,d\mu\le (t/b)^s M_1 Z_t .
$$

The [exception theorem](SeaTrim/Event.lean) permits $M=(D_*/b)^s(2^s P+M_1)$. A [stronger sufficient input](SeaTrim/Vacuum.lean), under the original gauge marginal, is

$$
D_*\int_S gp_t\,d\mu\le t^2(t/b)^s M_1 Z_t .
$$

All these bounds keep the same divisor even on the exception set. The interacting estimates on the miss or the exception mass are still required. No change of trajectory, milestone or score is requested.
