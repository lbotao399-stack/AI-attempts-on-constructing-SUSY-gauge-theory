# 有限程 scalar reference 障碍：内部 AI 审查

最后核对：2026-12-02（Asia/Shanghai）。

Issue #138 / Wilson–Majorana C15 / PR #274；指定科学输入
`d453923a50dacb9fc0fb10bb336ca8c1af8e9f0a`。
人类操作方沿用 live Issue 的 Renko6626。审查运行模型：`gpt-6.1-sol`。
本文件由来源审查子任务撰写；有限图/Fisher 推导的作者是另一个
`finite_range_math` 子任务。本审查者此前参与了来源核对及上下界路线讨论，
因此这是分开运行、重新核查成稿并独立重跑验证的内部 AI 审查，
不是与前期讨论完全隔离的盲审，不是外部人类审稿，也不是形式化证明。

## 审查结论

在成稿明示的 bare direct odd-L、m=W=0、固定有限读取范围、
range-dependent small-p 和实际 sharp-energy 选定强度范围内，
未发现阻断主结论的数学错误。式 (T) 的平方 L² 残差下界由成稿
给出的有限测度恒等式及所引原 predictor comparator 推出。
这不构成 C15、Issue #138 或完整 November admission 的通过声明。

本次检查了两个交付文件的完整内容：

- `finite_range_scalar_reference_obstruction_20261202.md`，§§1–10。
- `verify_finite_range_scalar_reference.py`，全部函数与实际运行输出。

来源核对还实际读取了 October `3456e5e75cf8d4cd558955a5c7638fba2d68f464`
的 `YM/RG/Block.lean:47–51,68–72,123–136,146–155` 与
`YM/Branch/Covariant.lean:13–34,56–67`；指定 head 的 W5
`odd_ratio_and_complex_tube.md:40–60,95–125,149–182` 及
`body_gauge/normalized_conditional_gauge_derivatives.md`；
#208 `3cae3ae77c5606b1be91e309bfd443b83778d612` 的
`coarse_lift_reference.md:23–33` 与 `actual_local_rms_bridge.md:90–114`；
N15 `17afe8b9a789252b287ff4faab11af546ad16052` 的固定 spin-structure
平移公式（Q1.d）；以及 Ward 来源
`82be13a88f2fc0b8f30fa39f2201da0fc538b63f` 的
`current_and_ward.md:14–31`。
本审查不另行认证 November 上游整体定理或完整 C15 catalog 条件。

## 核心核查

1. 原始 likelihood、每条 normalized noise bond 和 oriented Pfaffian 均保留。
   直接 block 的 M=D_W+QᵀQ 及 L^(−6N_c) prefactor 与 W5 一致，
   没有换成 ratio-three composition 的 contact。H_W 是 price 的和；
   旧 Ward action 等于 4H_W，β=4/g²。单位 quaternion generator 与
   旧 −iσ_a/2 的二倍长度差已明确区分。AP coarse translations 使用
   配对 signed permutations，而非忽略 thermal seam。
2. q_G 精确来自完整实际 prior，仅积分掉 G 外的 target links。
   score 的条件投影给出 (11)–(12)，覆盖每个随 β 变化的
   H-measurable 函数，因而无需假设有限维线性 reference span。
   源的 mixed leg、原始 contact、shifted interaction 和 signed terminal
   normalization 在 (4) 与后续范围说明中保留。latent flow 只用于 scalar
   identity，没有被误当成任意源插入的 transport theorem。
3. rooted tree gauge 的固定根 subgroup 自由作用，精确 predictor
   pushforward 因而分解为 product Haar 与任意 chord law；不要求后者
   有密度。右流的导数为 −Σs_e(B_e)，(16)–(19) 的符号正确。
   因 b 是根相邻树边，其方向无需额外共轭。electrical minimizer 的
   λ∈[−R_eff,0] 保证 (20) 的 correction 可由 loop price 控制。
4. 下界检验 y_i 使用实际 target Q_i(V)，不是 latent predictor Z_i。
   b 在 based word 中的 first/last/conjugating-pair/absent 四种情况
   全部给出精确 (23)。central dice 的 scalar part W₀−1 进入 remainder，
   price 二阶矩给出 (24)、(27)，不遗漏接近 −I 的事件。
   重复树干边也只改变有限 word constant。
5. 在 (26) 中 predictor–linear cross term 条件均值为零；其余乘以 t 的
   cross terms 分别由 (27)、(29) 和 Cauchy–Schwarz 趋于零。
   linear variance 的极限是 ||Cᵀa||²=c_F，predictor variance 的上界是
   pK_F||a||²，故 (30)–(31) 的分母与 p 因子正确。
6. 对 induced vertex-box，reflection 和严格 minimum principle 给出
   两个边界端点的非零电压差。外部路径的 series reduction 及 rank-one
   更新给出 (32) 的严格 δ>0。c_F²/(c_F+x)≥c_F−x 产生所述小 p
   阈值；最终 Ω(βp) 指平方残差，对应 RMS 的 Ω(√(βp))。
7. §7 的七个 based holonomies、21 个不同 pair 和 35 个 triple，连同
   七个 scalar traces，共 63 个 invariant traces，可区分 simultaneous
   SO(3) orbits，包括退化 rank 情形。成稿仅断言 trace image 上的连续
   descended function，没有误称 off-image smooth extension 或有限线性
   Wilson-loop action。§8 的 scalar extraction 不改变 raw-history TV
   是单独的代数恒等式，未被误用为本 Fisher 下界。
8. 另行核对了成稿后续补充：length-m 闭合 lift 按轴交换坐标步最多
   需要 m² 次，每次对应一个 conjugated plaquette；中间顶点仍在
   radius-m box 内。fine filling 与所有 comparator rectangles 因而落在
   radius-(mL+R_*+1) box 中，6(2R_*+2mL+3)⁴ 足以计数所用不同 fine faces。
   与 max-face 估计结合时重复 filling 的次数由 a_C 支付，无需再重复
   face 计数。complex score 的绝对平方扩展正确；spatial hierarchy
   与多次 RG induction 已明确区分。§8 新列的 f_hist 使用 composed
   q_comp,c、完整原 tags 与先前 normalized kernels，和指定 head 的
   dense-history 原测度一致，没有以直接 block 的 f 替换。

## 独立执行的验证

工作目录为当前交付工作区，实际执行：

```text
python -I -B outputs/verify_finite_range_scalar_reference.py
```

退出码为 0，输出：

```text
Graph projection: H V=16 E=32 cycles=17; F V=18 E=35 cycles=18
Exact R_H=15/32, c_H=17/32; R_F=15/37, c_F=22/37; gap=75/1184
Verified both Gram projections, electrical residuals, and rank-one update
Symmetric R=1 box: 8 rational unknowns; all 108 Kirchhoff equations verified
Boundary voltage difference=121/2737>0; exterior path length=5
Quaternion B-norm identities=315; adjoint-price bounds=45
Exact root-loop dual derivatives=540: absent=150, conjugating-pair=150, first-positive=120, last-negative=120
Exact rational threshold checks=24; D=0 identity also verified
PASS: exact finite algebra only; no physical integral was numerically evaluated
```

这些 exact rational 检查验证有限 graph、quaternion 与阈值代数实例；
没有数值计算实际 fine/tag/Pf 积分，也不替代对任意有限图、Haar
disintegration、实际 moment bounds 或极限步骤的手证。未运行 Lean，
未新增 formal PASS 或完整项目 build 声明。

## 必须保留的范围

结论的量词是每个预先固定 H 对应自己的 p₀(H)>0，不能改写成
固定任意 p 排除全部有限范围。选定强度满足实际 energy/loop moment
条件，不能改写成任意预定离散 calendar。固定 volume/body 的 entropy
选择不自动给出任意变体积轨迹的共同 good subsequence；成稿已明确
允许逐区间先固定合法 period 再选择强度。

图及所有 comparator/filling templates 必须满足原 period margin，
避免不同物理 links 被周期识别；所有有限 loop 的原生 fine footprints
均进入 (7)–(10)。later interacting W、临界 signed mass、随强度增大的
读取范围、完整源/jet/hull 价格与 November next-input closure 仍需各自证明。
