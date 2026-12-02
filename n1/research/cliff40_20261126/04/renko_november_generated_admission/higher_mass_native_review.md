# 独立内部 AI 审稿：质量源解析域与固定阶 q 累积量

最后核对：2026-12-02（Asia/Shanghai）。审稿人：单独委派的 OpenAI Codex 内部 AI 审稿代理；未参与两份证明的撰写。人类工作流负责人：Renko6626。本审查不属于外部人类评审或 Lean 形式验证。

审查对象是最终交付文件 `actual_mass_analytic_disc.md`、`actual_higher_q_cumulants.md`、`verify_higher_mass_source.py`、`verify_mass_analytic.py`。同时逐项核对了 `work/sources` 中的 pinned-chart、localized covariance、joint alarm、centered reference、pointwise trace、weighted hull、actual mass reduction 及原始 local mass source 材料。已通过正常 GitHub 只读连接器阅读 [Issue #138](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/138)。本次仅写此审稿文件，没有修改证明、验证脚本或远程资源。

## 1. 结论与准确范围

**PASS：在所列原始输入定理及其适用条件下，两份最终证明的限定结论成立；未发现需要阻断交付的数学错误。** 本审查核对了新推导与所提供实际源定理的接口，没有重新形式化整个上游构造。

| 审查项 | 结论 | 必须保留的范围 |
|---|---|---|
| 完整 commuting mass restriction 的零点排除与相对 connected log 幅度界 | PASS | 第一 bare `L=3, W=0, V=I` 阶段，原始实际后验，`norm_1(delta) <= gamma/32`；无空间求和结论 |
| 全阶 Taylor 系数及碰撞阶乘 | PASS | 全阶质量对数；原权重绝对系数求和另需 `sum tau_y < gamma/32` |
| 固定 `n>=3` 的实际 `cum_nu(q_1,...,q_n)` | PASS | `beta >= beta_adm` 且 `R_Y <= b_* beta/(2s)`，常数依赖 `n,s` |
| 固定阶 anchored source hull | PASS | 原权重满足 `kappa/B+mu < s/(n-1)^2`；大环面只对指定窗口求和，小直径环面可覆盖全部 tuple |
| 完整第 n 阶 commuting mass derivative 的空间 hull | 未证明 | q 累积量仅是全 singleton partition 项，其余 cycle/contact 项仍需空间估计 |
| 完整 mixed canonical physical sources、gauge determining support、共同 gauge complex germ、后续 RG/C15 admission | 未证明 | 两份文件明确排除这些结论；若将本结果直接提升为这些结论，则范围审查为 FAIL |
| 有限精确验证 | PASS | 两脚本共 **1557 项 finite fixtures**，不是实际 gauge 积分、均匀解析定理或形式证明 |
| Lean | NOT RUN | 本次 PATH 中未找到 `lean` 或 `lake`；不声称本次有 Lean 通过结果 |

## 2. 实际分母、Pfaffian 方向和源范围

两份证明都使用原始零质量源位移下的 `nu_I`。它含完整 tag sum、原 likelihood/noise 和正的、原定向 bare Pfaffian。没有把一个 source-dependent probability law 当作原始后验使用。

对解析质量源，`F_delta = Pf(C_f(M+B_delta))/Pf(C_f M)` 乘回原始密度后，分子中的 fine-Pfaffian 分母恰好消去。`E_nu F_delta` 因而是原始位移源分子除以原始零源 scalar conditional denominator。后续 coarse Berezin 积分的 signed terminal denominator 没有被改成这个正概率分母，也没有获得新的下界。

位移号 `M+B_delta`、`q_y=Tr(P_y R)/2`、rank `P_y=12` 与所提供的原始质量约定和 weighted hull 的式 (14)–(18) 一致。复数位移仍使 `C_f(M+B_delta)` 对 transpose 反对称。Pfaffian 商平方为 determinant，且商和 `exp[Tr log(I+R B_delta)/2]` 在原点同为一；在连通、可逆的源域上，两者之比的平方恒为一，故方向固定为同一分支。这里没有逐点另选平方根。

每个站点的 Pfaffian moment 最高质量次数为六，但其 logarithm 通常有无限多阶。文件保留了这个区别，重复源标签、接触项和饱和项均未删除。全体原始 odd 权重 `h,rho` 没有被变更，也没有被本质量 restriction 的结果所覆盖。

当前 recipient 源文件使用交付文件明确给出的 PR #274 head `02772c7d56e2b3d85d3972703c3eb7b7e15a5421`。这些源文件正文提到的旧 input revisions 只是其研究输入，最终文件已经明确区分二者，没有把旧输入 commit 当作新文件存在时的 commit。

## 3. 复数质量位移与 weighted twirl

解析证明的关键步骤可以通过以下逐项检查：

1. **位移 inverse bound。** 由 `Re M >= gamma I` 和 `||B_delta||=||delta||_infty` 得 `||(M+B_delta)^-1|| <= 32/(31 gamma)`。该推导不要求矩阵 normal，也不要求位移实数。只 complexify 外部质量源，gauge 积分域和概率权重保持实数原域。
2. **有限秩计数。** `||R B_delta||_1 <= 12 gamma^-1 ||delta||_1`，因此 trace-log 不带全体积因子。`|L_delta| <= 6/31`，而 `exp(6/31) <= 31/25`，得到 `|P-1| <= 6/25` 及 `|P| >= 19/25`。相同结论对 deterministic replica 成立。
3. **weighted twirl 的适用性。** 同一全局 colour conjugation 保持原始 tagged law 和 forest slice。复数质量源在每个站点都是 colour scalar，所以 `L_delta`、`L_delta^0` 及其差的 phase multiplier 都 invariant。`w=conj(Z)/|Z|` 在 `Z=0` 处定义为零，确为有界可测合法测试量。无需 `w` 对源解析，也没有对它求导。
4. **同一 multiplier。** 固定一次 `w` 后，对整条源线积分使用它；`E(wZ)=E|Z|`，`t_w<=sigma^2`。没有把不同位移处的最优 phase 不合法地拼在同一等式中。
5. **随机 inverse 与确定端点。** 在 exact two-defect identity 中，仅对中间随机 inverse 使用 pointwise bound；向量 RMS 估计作用于 `R_zeta^0 v` 和 `(R_zeta^0)^*v` 这些确定向量。Cauchy–Schwarz 使用正测度 `|w| dnu`。不存在把随机端点代入 deterministic-vector lemma 的错误。
6. **原始 Q。** `Q` 始终是实际 raw path average；Gram 差拆成两项线性差与一项 `J^T J`。没有假设 path average 正交。常数为 `a_*=(8+5 ell^2)/3=88/3`、`d_*=8+2 ell=16`，与实际输入一致。

因此 `E|L_delta-L_delta^0| <= A_* sigma^2 ||delta||_1` 合法。随后 exponential 的 `31/25` 因子与 logarithm 的 `25/19` 因子给出恰当的 `C_*=(31/19)A_*`，没有遗漏常数。

可选的 pointwise 复位移版本也成立：`M_0+B_zeta` 仍是 spin/site 矩阵张量 `I_3`，所以线性 defect 的 partial colour trace 可在两个 flat inverse 之间抽出。位移是 cell diagonal，Combes–Thomas 共轭只改变 Wilson shifts，成本为 `gamma/4`；`K=4/gamma` 足够。其 `81` 个相邻 cell 计数对 nearest-neighbour metric 是保守上界，替换原 source 的 max metric 不破坏这个证明。

## 4. 全阶系数与原质量权重

多指标 Cauchy 半径 `r_y=R_* a_y/n` 的总和为 `R_*`；先取内部半径再取极限合法。式 (15) 保留 `a!` 与 `prod a_y^{a_y}`，式 (16) 使用 `a! <= prod a_y^{a_y}` 和 `n^n <= e^n n!`，包括所有重合标签。

原权重系数范数中的式 (19) 由 `r_y=R_* tau_y/T` 和次数为 n 的多指标数 `binomial(p+n-1,n)` 得到，求和为 `(1-T/R_*)^-p-1`。此处必须保留 **`T=sum tau_y<R_*`**，不能把它描述为任意给定原质量半径的无条件结论。最终稿已保留这个条件。随被测试站点数 p 的显式成本同样保留，不能由该式推出任意远处 source partners 的 rooted sum。

## 5. 高阶 q 累积量的真正新增步骤

审查确认此证明没有把 pair covariance 衰减直接外推到高阶 cumulant。

首先，在同一个 identity-exterior restricted cube 测度 `pi` 内，加入 real linear coordinate tilt 不改变 Hessian 或其空间共轭估计，反射 cube 的协方差证明仍适用。未倾斜测度的共同 colour pi rotation 使每个坐标均值为零，因此 `psi''(t)<=2/(beta g)` 给出 sub-Gaussian 坐标矩，`c_p` 的 Gamma 常数与 layer-cake 积分一致。

`grad q_y(0)=0` 由同一对称性成立；cube 内的线段 `tx` 合法。两次微积分给出 quadratic amplitude 和一次导数矩估计。最终稿的显式上界

```
H_1 = B_2 N_0^2 [V_b^2 + 5^4 V_{2b}],
H_{2,s} = B_2 N_0^(3/2)
  [V_b sqrt(V_{2b-2s}) + 5^4 sqrt(V_{4b-2s})]
```

分别来自 Hessian row sum 及其加权平方和，`s<=s_0<b` 确保有限。这里没有将无条件 alarm moments 移植到受条件限制的辅助测度。

对 k 个因子的 product gradient，Holder 指数 `2k` 与 Minkowski 给出 `G_k beta^{-(k-1/2)}`。将两个 product 代入真正适用于任意 smooth pair 的 weighted covariance inequality，得到 `beta^{-(k+l)}` 与 cut distance 的指数衰减。这一步控制的是 product covariance，强于只知道单个 q 之间的 pair covariance。

MST 最长边长度至少为 `R_Y/(n-1)`，删边所得 cut 的每个 cross distance 至少为该边长。重复 cell 的零长边不影响结论；全重合时可任选非平凡 cut。

接着，以两侧向量边缘分布的独立乘积仅作有限代数比较。其混合 cumulant 为零，而 crossing block 的 moment 差就是已控制的 product covariance。每个 partition 的乘积 telescope 至多产生该 partition 的 block 数 k；乘原系数 `(k-1)!` 后，恰得到 `S_n=sum k! S(n,k)`。`C_*=2 n^2 c^2 H_{2,s}^2/(g A^2)` 与各 moment 的 `A^|T| beta^-|T|` 兼容。因而式 (4.5) 的全部 beta 次数和组合因子正确。

## 6. 从局部辅助测度回到原始后验

对全部非空 labelled subsets `T` 使用同一个 Ω、Ω⁺、good event G 和同一个 identity-exterior law `pi`。固定 exterior 和原 uniform tag samplers 后，先取消 exterior-only factors，再对实际 normalized conditional ratio 求导；整个 oriented Pfaffian 仍在内部密度中。这个顺序与 supplied localized theorem 一致。

对原始 product `P_T`，`|q_y-q_y^0|<=U=12/gamma`。`C_{1,k}` 的 k 个 product-rule 项、`J_s=[N_0 V_{4b-2s}]^1/2` 及 `C_{2,k}` 的 exterior derivative envelope 都足够。compact exterior unit-tangent 常数 `24 gamma^-2 m_1^tan exp(2 alpha)` 来自 rank-twelve trace 及两条 compact inverse legs；因为 `alpha>b`，可下降为所需 `2b` rate。

`E_s` 的平方 lattice sum 正确吸收 mixed score 的 gauge finite-range 项和 Pfaffian exponential 项。将 covariance prefactor `2/(beta g)` 与 `(beta+1)/beta<=2` 合并，给出 `D_k=C_{2,k}+4 C_{1,k}E_s/g`。每 cell 最多 `4L^4` 条 free links，再乘路径长度 `ell_*` 及 n 个 source roots 的 exterior sum，得到文件中的 `E_k`，没有缺少 volume 因子或 source 数量因子。

恢复 `G^c` 时，单个 product moment 的额外误差至多 `2 U^|T| p_bad`；对所有 partition 再 telescope，得 `S_n U^n[E exp(-sa/2)+2p_bad]`。所有均值、product moments 及分母变化均已进入此式，没有先拼接来自不同 normalized measures 的 moments。

取 `a=ceil(2R_Y+(2n/s) log beta)+1`，可核算

```
exp(-sa/2) <= beta^-n exp(-sR_Y),
2(R_Y+a+2r_0)+1 <= [3b_*/s+4n/s+5+4r_0] beta.
```

`T_n=sup_{x>=1} x^(n+4) exp(-b_*x/2)` 在文件给定的 `x_n=max(1,2(n+4)/b_*)` 处达到。短距离条件使 alarm 的指数余量足以吸收多项式前因子，得到式 (6.1)。因此整个环面的体积可以任意大，但 tuple 的直径窗口必须保留；该误差推导不能在固定 beta 下给出任意远距离衰减。

## 7. 原权重 source hull 与完整质量响应的区别

MST 的 deterministic shortest path union 长度至多 `(n-1)R_Y`。每条 path 用原半径 B 的 balls 覆盖，可得 `coverNumber<=2(n-1)+(n-1)R_Y/B`；原 cover 约定要求 full union 连通，路径交点确实保证这一点，不要求 centers 自成连通集。

原 geometric price 消耗 `(n-1)(kappa/B+mu)R_Y`。余量为 `delta_n=s/(n-1)-(n-1)lambda`，所以条件 `lambda<s/(n-1)^2` 恰当。anchor 在 path 内部时，`d(o,X_1)<= (n-1)R_Y`，而其余根到 `X_1` 的总距离也至多 `(n-1)R_Y`；均分剩余指数给出 `V_{delta_n/[2(n-1)]}^n`。`L^{4n}` 的 fine-site 计数、`exp[2kappa(n-1)]`、原 `tau_*^n` 都已保留。去掉 canonical ordering 和碰撞阶乘仅用于上界，不改变物理 Taylor 定义。

式 (8.1) 的三阶质量导数还包含三个 `Cov(q,b)` 与 `E c`，相对 reference 只把最后一项改成 `E c-c^0`。重合三标签时是 `cum_3(q)+3 Cov(q,b)+E c`，Taylor 系数再除以 `3!`。一般 partition 公式也正确。因此 q 累积量空间定理确实只控制 singleton partition 项；不能将它的 `beta^-n` 当作完整质量导数的衰减率。

固定正 `lambda` 时，现有 hull 付款条件仅允许 `n<1+sqrt(s/lambda)`。最终稿已明确记下这个障碍。它表明当前证明不能直接全阶空间求和，未构成实际 gauge theory 的反例。November Crop/Pack 另需真实 gauge determining support 和共同 complex gauge domain；当前 hull 只记录 sources 及连接几何。

## 8. 独立执行结果与检查能力

在本审稿代理中实际执行：

```
python -I -B outputs/verify_higher_mass_source.py
python -I -B outputs/verify_mass_analytic.py
```

两次均 exit code 0。

| 精确检查类别 | 数量 |
|---|---:|
| rank-twelve saturation | 9 |
| oriented Pfaffian | 18 |
| complete mass derivatives with collisions，至六阶 | 27 |
| 三阶响应全部 partitions | 4 |
| pairwise-independent negative controls | 16 |
| independent-cut cumulant cancellation | 15 |
| wrapping MST 与 anchor reserve | 1082 |
| 第一脚本 rational analytic-disk majorants | 2 |
| complex-shift nonnormal two-defect identity | 40 |
| complex oriented rank-twelve Pfaffian ratios | 20 |
| complex trace-log coefficients，至八阶 | 320 |
| 第二脚本 rational disk constants | 4 |
| **合计** | **1557** |

第一脚本使用有理数；第二脚本使用实部与虚部均为 Fraction 的 Gaussian rationals。检查没有浮点容差。Pfaffian fixtures 保留每站点六对及共同 orientation reversal，验证归一化商的代数；这些 finite fixtures 不是完整 Wilson matrix 或实际 tag/gauge ensemble。它们不测量、也不证明 physical posterior 的混合率。均匀性、适用域和原分母的合法性来自已审阅的书面推导及其明列上游输入。

`Get-Command lean,lake -ErrorAction SilentlyContinue` 未返回命令；本次未执行 Lean。上游 source note 曾记录的独立 Lean 小引理，不计作本次或两条新定理的 Lean 验证。

**最终意见：限定结论 PASS；没有遗留的阻断性修订项。交付时应保留解析总源半径、短距离窗口、固定 n 原权重价格条件，以及 singleton 项与完整质量响应的区别。**
