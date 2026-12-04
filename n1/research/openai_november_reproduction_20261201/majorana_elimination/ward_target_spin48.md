# The positive-spin stencil on three target-coupling descendants

At $N=48$, $m=-1/2592$ the [three RHMC receipts](ward_target_trajectories48.json.xz) have sea coupling $4\log48$, matched valence mass and origins $0,24$. Parent labels are $0,1,3$. Each chain accepted four trajectories of length $0.06$. Average the two origins on each field. At separation $j$, project each real ordered entry by averaging it with the opposite-spin entry at $48-j$ with exchanged electric and magnetic planes. Exact spin adjunction preserves the full physical Gram under this projection. On these descendants the effective origin grid depends on $j$.

Use the positive-spin projected Gram at $j=15,16,17$. For the clover mark $2E-B$, its quadratic reading is $4G_{EE}-2G_{EB}-2G_{BE}+G_{BB}$. Take its second difference with coefficients $(1,-2,1)$ at the three clocks and divide by 36, the absolute sum of the expanded coefficients. On a physical spectral atom it has the nonnegative factor $(1-e^{-E_i})^2$ times the quadratic weight at 15. The [interval replay](check_ward_target_spin48.py) gives, in parent order and in units of $10^{-12}$,
$$
 [-6521,-6506],\qquad[-8197,-8181],\qquad[-9536,-9521].
$$
Every nonnegative normalized field mixture violates this one physical inequality by more than $6506/10^{12}$.

For arbitrary real field weights $w$ of sum one, use the electric diagonal at 17, its second difference on $15,16,17$ divided by four, and the $2E-B$ test above, in this order. All three are nonnegative in the physical Gram and have absolute coefficient sum one. Write $R$ for $10^9$ times the matrix of the three tests, with fields as rows. Its measured intervals include the projected solver enclosures and each field's target-coupling fundamental lifts. With midpoint $A$ and radius $B$, the induced column-sum norm satisfies $\||A^{-1}|B\|_1<1716/10^6$. The solution of $Rz=-\mathbf1$ differs from $-A^{-1}\mathbf1$ entrywise by at most $(I-|A^{-1}|B)^{-1}|A^{-1}|B|A^{-1}\mathbf1|$. Its coefficients satisfy
$$
 10^6 z\in [2154,2190]\times[11074,11256]\times[129719,129981],
 \qquad \frac{1000}{\|z\|_1}>6972.
$$
If every original ordered reading occurring in the projected stencil misses the physical reading by at most $\epsilon$, then each projected test misses by at most $\epsilon$. Positivity and $w^TRz=-1$ give $10^9\epsilon\|z\|_1\ge1$. Hence $\epsilon>6972/10^{12}$ for every normalized signed mixture. This is a finite comparison on the two measured origins.

Form each determinant from the projected rows on its specified pair of fields. The six ordered distinct pairs or all nine ordered pairs receive equal weights. The [unprojected Ward determinants](check_ward_target_trajectories48.py) use the two originally measured origins at every separation.

| Pair sampling | $10^{18}P(16)$ | $10^{18}\widehat\delta(16)$ |
|---|---:|---:|
| Distinct | $[180482,180709]$ | $[-15629,-15373]$ |
| With replacement | $[169626,169854]$ | $[182180,182436]$ |

Li Botao, human operator. Internal OpenAI Codex reviewer scope_review independently decoded the hexadecimal input, derived the signed separator and verified the projected and original determinants.
