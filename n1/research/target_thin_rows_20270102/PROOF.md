# A reference reading determines the effective vector

This is a proof of the transport part of [Schedule field equations, Lemma 3 and §3, (7)–(14a)](../overlap_adjoint_20261205/overlap_schedule_field_equations_dec26.md#3-null-fields). Its scope is the same separation test as in the [rank argument](../target_thin_rank_20270102/PROOF.md). All lattices in an experiment use its fixed array, coupling, cutoff, mixture and maps $\psi,\phi$. The reference level has been reindexed to zero.

## Downward and upward maps

Write $A_s$ for the normed space at level $s$, $E$ for the common coordinate space, $D_s$ for the column and $e_s$ for its normalized read. Let $T_s$ take one step down and $U_s$ be the invertible change of coordinates going up. The identities in [Chain](TargetThinRows/Splitting.lean) are
$$
e_sD_s=1,\qquad T_sD_{s+1}U_s=D_s.
$$
The first amounts to including the inverse of the projected stencil in the read. The second is (7). An instance must use the step with the sum over children. The different levels may have different array spaces. Put $Q_s=1-D_se_s$ and $p_s(x)=\max(\|e_s x\|,\|Q_s x\|)$. Define
$$
v_0=e_0,\qquad v_{s+1}x=e_{s+1}x+U_s v_s T_s Q_{s+1}x,\qquad G_s x=x-D_s v_s x .
$$
This evaluates every correction in (9) once. Indeed $T_sG_{s+1}=G_sT_sQ_{s+1}$ by intertwining. At zero, $e_0G_0=0$. If $A^{\uparrow}_h=U_{h-1}\cdots U_0$ and $T_{0,h}=T_0\cdots T_{h-1}$, then
$$
v_h x=A^{\uparrow}_h e_0 T_{0,h}x .
$$
This is the **unique** choice of $v$ for which $e_0 T_{0,h}(x-D_h v)=0$. See [the recursion](TargetThinRows/Effective.lean) and [the anchor proof](TargetThinRows/Anchor.lean). No norm estimate or conditioning of the inverse on a complementary subspace enters uniqueness.

## Estimates on exactly the same steps

Use the [one-step data](TargetThinRows/Original.lean) corresponding to [Columns (3), (4), (7), (8)](../overlap_adjoint_20261205/overlap_schedule_columns_dec26.md). Assume $\|D_s u\|\le d_s\|u\|$ and
$$
\|U_s u\|\le a_s\|u\|,\qquad p_s(T_s x)\le b_s\|x\|\quad(e_{s+1}x=0),
\qquad a_s=C_s L_s^{w-4},\quad b_s=C_s L_s^{-(w-3)} .
$$
Here $w\ge3$, $C_s\ge1$, $y_{s+1}=L_sy_s$ and $y_0\ge1$. The index $s$ on $L,C$ denotes the step ending at $s+1$ in the upward order. Use $(4 C_s)^{30}\le L_s$. [The power comparison](TargetThinRows/Power.lean) follows from the stronger choice $(4 C_s)^{1000j}\le L_s$ in [Schedule breaking (1)](../overlap_adjoint_20261205/overlap_schedule_breaking_dec26.md) for $j\ge1$, with the constants covering this weight. The estimate on $T_s$ is needed only on the kernel of $e_{s+1}$.

The ratio $a_sb_s=C_s^2/L_s$ is at most $1/2$. Since $e_{s+1}Q_{s+1}=0$, induction gives $\|v_s x\|\le2p_s(x)$ and
$$
\|v_{s+1} x-e_{s+1} x\|\le 2a_s b_s p_{s+1}(x)\le L_s^{-9/10}
\quad\text{if }p_{s+1}(x)\le C_s .
$$
The last inequality uses the stated scale choice. See [stability](TargetThinRows/Estimate.lean) and [the exponent](TargetThinRows/Decay.lean). No summation over redundant rows with small effective vector is used.

For $s\le h$ put $T_{s,h}=T_s\cdots T_{h-1}$. The same recursion bounds $\|T_{s,h}G_hx\|$ by $(1+d_s)p_h(x)\prod_{s\le i<h} b_i$. Multiplying by the upward norm **before** taking the scale bound gives
$$
\|A^{\uparrow}_h\|\,\|T_{s,h}G_hx\|
\le \|A^{\uparrow}_s\|(1+d_s)\,p_h(x)\prod_{s\le i<h}a_i b_i .
$$
See [propagation](TargetThinRows/Propagate.lean) and [the joint estimate](TargetThinRows/Joint.lean). The coarser bound $\|A^{\uparrow}_h\|\le y_h^{w-3}$ is enough for the raw exponential error. Using it separately here would lose the gain.

For $\nu$ rows $x_j$ of price at most $C_{h-1}$ and $\|\alpha\|_\infty\le K\|A^{\uparrow}_h\|$, [the sum estimate](TargetThinRows/Combination.lean) gives
$$
\left\|T_{s,h}\sum_j\alpha_jG_hx_j\right\|
 \le \nu K y_h^{-1/20} F_s,\qquad
 F_s=\|A^{\uparrow}_s\|(1+d_s)y_s^{1/20} C_{\max(s-1,0)} .
$$
For $s<h$ the last ratio absorbs $C_{h-1}$ and the ratios telescope against $y_i^{1/20}$. At $s=h$ the factor stays in $F_h$. These two cases are separate in [the scale estimate](TargetThinRows/Schedule.lean) and [the envelope](TargetThinRows/Profile.lean). The final application bounds $F_0$ uniformly at each fixed outer index. [A sufficient cap](TargetThinRows/Reference.lean) uses only the reference data.

## Original lattice measurements

At one grid, write $\mathcal I$ for `Paper.latticeIntegral` before dividing by $Z_\mathrm{vac}=\mathcal I(1)$, and let $W$ be the product of the external insertions in their prescribed order. Separate the linear map $F$ to raw observables from its scalar extraction $\sigma$. Put $\widehat F(x)=F(x)-\sigma(x)1$. [Registration](TargetThinRows/Insertion.lean) requires equality of the actual array insertion at coordinate $V$ with $\widehat F(D_h A^{\uparrow}_h V)+\delta(V)1$. The normalization of the stencil, including any fixed reference volume, belongs in the registration. For $\sum_j\alpha_j v_hx_j=A^{\uparrow}_h V$, put $R=\sum_j\alpha_j x_j$, $G=\sum_j\alpha_j G_hx_j$. Linearity gives (13) exactly,
$$
\operatorname{pack}(V)= F(R)-\widehat F(G)-(\sigma(R)-\delta(V))1 .
$$
The scalar in parentheses can be large. No bound on it is used.

Here are the two inputs for each **individual** row in [the price condition](TargetThinRows/Pair.lean).

1. [Raw deletion](TargetThinRows/Raw.lean) requires $F(x_j)$ tame, $\mathcal I(F(x_j))=0$ and
   $|\mathcal I(F(x_j) W)|\le C y_h^P e^{-d y_h}|Z_\mathrm{vac}|$ with $d>0$. The row estimate and the crude lift bound give an exponentially small reading with power at most $P+b$ if $b\ge w-3$. The empty reading stays zero.
2. [The lower-level estimate](TargetThinRows/Reading.lean) is applied to $x=G_hx_j$ separately for $W$ and $1$. For either choice $B$, require a [mixed record](TargetThinRows/Separated.lean) with $M_h=0$ and
   $$
   M_s\le k_s(M_{s+1}+\|T_{s+1,h}x\|),\qquad
   0\le k_s,\qquad k_s(1+F_{s+1})\le D t_s^Q e^{-r t_s},
   \qquad t_s\ge\max(1,s),\quad r>0 .
   $$
   Here $F_s$ is the scale envelope above. The bottom comparison is
   $$
   |\mathcal I(\widehat F(x) B)|\le H(\|T_{0,h}x\|+M_0)|Z_\mathrm{vac}| .
   $$
   One way to supply it, [from_density](TargetThinRows/Density.lean), takes integrable representatives $f,g$ of the two original integrals $\mathcal I(F(x)B),\mathcal I(B)$ on one measure. Bound $|f-\sigma(x)g|$ by $(\|T_{0,h}x\|+M_0)$ times an integrable majorant of integral at most $H|Z_\mathrm{vac}|$, with $M_0\ge0$ and the stated tameness. This permits cancellation on the common history before taking the norm.

The factors and bottom comparison encode the remaining use of [Products (10)](../overlap_adjoint_20261205/overlap_schedule_products_dec26.md) and the vacuum estimates below the reference level. In particular the factor estimate includes the next envelope. The proof of [all_mixed](TargetThinRows/Separated.lean) uses decay to make the factors with the envelope at most one beyond a fixed index. Before that index a finite power of one constant suffices. The power does not depend on $h$. Scaling a single row by $\alpha_j$ scales its record values by $|\alpha_j|$, keeping its factors. The family estimate with one row now bounds each scaled integral by $J y_h^{-1/20}|Z_\mathrm{vac}|$. [Tameness and finite summation](TargetThinRows/Correction.lean) give the final bound with $\nu J$ for **both** readings. The integrals are taken after scalar subtraction and always with the spectator on the right. This proves the passage [Tower.pass](TargetThinRows/Pass.lean) used for (14a).

## Selecting independent directions

[The initial tests](TargetThinRows/Native.lean) implement the forward argument of Lemma 3. At each index, probe $i$ is bounded on the columns of a fixed basis of $E$ and on rows $j<i$. Its readings of rows $j\ge i$ tend to the Kronecker values. All readings on the residuals $Q_hx_j$ tend to zero. The finite stencil determines a bound on the probes restricted to the columns. The probes need no uniform bound on the whole array space.

Discard the small entries above the diagonal and replace the diagonal by ones. With $B\ge1$ bounding the remaining entries and the restricted probe norms, forward substitution gives a lower bound $(1+B)^{-\nu}$ in the maximum norm. Restoring the small entries and pulling back through the probes gives the eventual lower bound $(1+B)^{-\nu}/(2B)$ on synthesis by the uncorrected reads. See [Front](TargetThinRows/Front.lean) and [MeasuredLower](TargetThinRows/MeasuredLower.lean). Coordinates on the range extend by [Hahn–Banach](TargetThinRows/Extension.lean). When the last step size tends to infinity, the effective rows retain an eventual positive lower bound. No assertion concerns the direction of a redundant row that tends to zero.

[The test quantifier](TargetThinRows/Experiments.lean) fixes the experiment first. For all sufficiently late outer indices $u$ one choice of costs must work for all sufficiently late inner indices $v$. The mesh is $N_{\psi(u),\phi(v)}/p_{\psi(u)}$. A **single** tower at $(u,v)$ supplies the rows for all experiments. The map $F$, extracted scalar and mixed records can encode the particular experiment. This implements cutoff first and period second. [Assembly](TargetThinRows/Combined.lean) and [the interface](TargetThinRows/Interface.lean) supply the lattice part of the preceding rank theorem.

## What remains

The hypotheses in [pricedSparse](TargetThinRows/Bundles.lean) and [from_lattice](TargetThinRows/Root.lean) still require the actual step and columns with the displayed bounds, the physical stencil readings, both integral inputs, and the identification of the inserted words on the selected array. The short-distance comparison, dimension of the classical kernel, coverage and registration of the experiments, bare array and null reference, quotient and limit laws are separate inputs. Constants may depend on the fixed outer index where indicated. This packet supplies no uniform infinite-volume pressure estimate and makes no claim of unconditional existence.

The source for the row argument is Git blob `674823e519b703f01a1f50f78ac91f3258a65b38`. The comparison uses the exact [rank packet](../target_thin_rank_20270102/README.md) adopted in [#3084](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/3084).
