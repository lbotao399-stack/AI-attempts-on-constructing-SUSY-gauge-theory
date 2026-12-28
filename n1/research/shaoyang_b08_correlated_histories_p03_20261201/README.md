# B08 P03: shared-exterior covariance and actual two-history inverse tails

**结论：协方差已严格约化到闭环，并得到带完整常数的上界；现有结果仍不足以证明它小于 #223 的截尾误差界。原物理权重的二阶逆矩路线则有真实反证。**

人类操作者：郭绍阳。作者：ChatGPT，GPT-6 Astra Pro，/root、
/root/covariance_bound、/root/structural_inverse。独立内部 AI 审阅：
/root/independent_review。保留李博涛在 #147/#149 的原负责人身份。

## 新增结果

| 结果 | 精确结论 | 适用范围 |
|---|---|---|
| 共享无环外场 | 两个协方差分别等于零 | 完整原规范积分；不提供行列式下界 |
| 共享含环外场 | 只剩 r 个环变量；Poincare 常数至多 (4/3)exp(12 beta r) | 同一原测度，完整 Berezin 源 |
| 两项抵消的定量界 | 有号差 ≤ C_H sqrt(D_F D_G−\|J_FG\|²) | 完整环导数 Gram；值仍待控制 |
| 全源导数界 | D(E[f\|K]) ≤ r(sqrt(12)exp(6 beta)+sqrt(27)beta)² E_q\|f\|² | 源、密度导数和原归一化全部保留 |
| 原物理测度负对照 | Wilson 环方差 ≥ N^(-48)/39200 | 0≤m≤1/2592；不是 B08 系数的反例 |
| 原两历史尾 | 局部尾为常数 × R^(-2)log R；二阶矩发散 | 同一 J_N 内的真实负质量穿零点 |
| 分数逆矩 | 每个有限 N 有 1<q<1+1/(16N^4) 的全场矩界 | 显式常数；不提供统一 q>1 或行列式余量 |

森林消项利用规范冗余，因此共享森林后，规范不变量的两个历史仍然独立。
含环情况下不能把协方差删去，也不能由正 Gram 推出它足够小。

两历史尾针对完整原核 K_delta 和原权重的绝对 Pfaffian 概率，
包含正确的物理归一化。它不说明积分后的 delta 为零，也不替代
#245 保留多项式分子的规范概率方法。

## 同一质量窗口与截尾比较

保留 beta_N=4logN、t=N/3，以及
J_N=[max(-1/2592,-3/(25logN)),1/2592]。

若实际归一化导数项有速率 −rho NlogN，且共享环数 r/N 的上极限为
kappa，协方差上界的速率至多 −rho+48kappa。要快于 #223 已证明的
−5/2 截尾包络，需 rho>5/2+48kappa；这个源的衰减估计尚未取得。

#223 的误差没有有限数值 onset。这里没有虚报 N=36 积分、实际
调谐质量、分子端点、行列式余量或新增评分。

## 证明与验证

- [外场、环变量、完整导数与物理负对照](forest_and_cycles.md)
- [原两历史尾及质量窗口](physical_two_history_tails.md)
- [结构性分数逆矩](fractional_moments.md)
- [实际截尾比较与缺少的量](comparison_and_scope.md)
- [独立审阅](independent_review.md)
- [实际运行记录](RUNS.md)
- [输入整 SHA 与文件哈希](sources.json)

在有 SymPy 1.14.0 的 Python 中，从仓库根运行：

    python -I -B n1/research/shaoyang_b08_correlated_histories_p03_20261201/verify.py

四个精确 CPU 程序检查非交换 SU(2) 换元、原 Casimir、复数有号协方差、
完整归一化、分数矩常数和乘积极点积分，并包含会失败的替代做法作为
负对照。有限检查不冒充原全体积积分或跨尺度证明。

## 输入与交接

- main：e071c72aa4c73ff5faa50a160e38365ca1f70cc9
- #245：6e08bd5efbb9995ed377675402aa3961b269e509
- #223：c9db87beb60f435f279905616445aeb4fd897132
- 分支：shaoyang-susy-pro-20261201-p03；目标：main；保持 draft。

下一步需要同一 J_N 内的完整环导数 Gram 或有号协方差估计，
以及使用原真空、原 current 和原截尾的修正后行列式余量。
不修改评分、负责人或共享协调记录。
