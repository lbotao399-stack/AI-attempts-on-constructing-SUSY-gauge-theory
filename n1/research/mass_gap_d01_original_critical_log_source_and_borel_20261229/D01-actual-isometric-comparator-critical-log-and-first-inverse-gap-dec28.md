# D01/U08/U09 original #1302 comparison: critical logarithm and missing first-inverse donor

Research only. Use the exact original #1302 head fdad1a9816c7db779731f9cbe78b1ad604a87c4a and all its actual hierarchy assumptions. No stronger norm or score is claimed in this note. A full low contribution may be nonzero, as the reflected current test establishes. The following addresses a *possible stronger interior absolute variation* requirement and the actual source-weighted bound that would supply it.

## 1. Sharpen the deterministic comparison's local leading estimate

Actual Interval `overlap_window_interval_dec28.md` §2 invokes Tangent (blob 50e9ee7f6f6be6e8ea8f33d042fa987b5dd20228) §3, Isometry (blob e5e39506ee4c2425cce3bf2e9c3134696f238e59) §§2–3 on fixed sufficiently large order J and ratio L. In Tangent notation I=log L/(8π²), C_A=8, μ=L^-1. Here R is the design tangent and G the actual native open-response Taylor coefficient with exterior pole removed. No convolution is inserted into physical rows. Tangent (4) proves ||R||_c²=4 C_A I+O_J(1), ||G−R||_c≤C_J, ||Y−G*||_c≤C_J by (4)–(5) and the cell adjustment. The displayed auxiliary covariance on the centered zone is bounded by C_J/(|k|²+μ²), and G−R has bounded symbol uniformly. Therefore the mixed inner product of R with G−R on the auxiliary covariance is bounded in absolute value, not just O(√I): outside a fixed small ball all symbols are bounded; inside, the absolute integral is bounded by C_J∫_0^{r_*} r³/[r(r²+μ²)]dr≤C_J r_*. Include the finite spin/color normalized traces. The auxiliary R squared calculation is already 4 C_A I+O_J(1). Consequently auxiliary G squared is also 4 C_A I+O_J(1). For actual joint covariance the *last paragraph* of Tangent §3 gives the difference-of-squared-readings bound O_J(1), via fiber endpoint D, residue averages, the bound L^-4||R D||_HS²≤C_J(1+|p|^-2) and the same for G, differences and duals. The integrable p bound applies to products by Cauchy–Schwarz exactly as stated, without assuming independent aliases or children. Thus actual ||G||_c²=4 C_A I+O_J(1). This uses the bounded symbol in Tangent §2, not merely the norm difference. The same fixed-J argument applies to the J−1 spin boxes in Interval §2, which explicitly transports Tangent estimates with unchanged residue masses and bounded auxiliary covariance.

The exact square completion in Tangent (6) and Isometry §3 gives

b_T=b_X+δ_j=−(1/2) C_A I + (1/2)||G||_c² − (1/2)||Y−G*||_c² + O_J(1) = (3/2) C_A I + O_J(1).

So the error O_J(√I+1) in Isometry (5) can be strengthened to O_J(1) on these same inputs. There is no sign on the O_J(1) term, and the subtraction of the squared mismatch is nonpositive. This is not a strict improvement of the logarithmic coefficient or a quantitative physical source estimate.

## 2. Correct critical exponent on the original fitted trajectory

Weights (blob 3f366fb7db1eace873935771c704eee5172b7592) (1) gives Σ log L/β=(π²/3)log(x_t/x_i)+O, with β~9x/11 (not x). Mesh (blob fd21d7e773e1489b33df07043e00ae9acc23fa50) (1) gives z/2=−b_X/β + telescoping bounded term plus summable residual. Product/Interval §4 gives log||D_j^-1||=−δ_j/β+o(1/x). The ideal squared comparison factor (omitting prefix) therefore has log

−2 Σ b_T/β=−(3 C_A/(8π²)) Σ log L/β + uncontrolled at-most O_J(Σ1/β)=−log(x_N/x_u)+ uncontrolled O_J(Σ1/β).

The coefficient is exactly ONE (C_A=8). At fixed L plateau, the O_J(1) per-step term is at worst O_J((log(x_N/x_u))/log L), and o(1/x) adds o(log x_N) but not a signed summable bound as written. The actual proven Interval(2) is ||T||²≤C a (1+N)^−δ for some δ>0 (using prefix ||B_{s,u}||²≤C a_u (1+u)^p, u=N^θ, and sacrificing part of the gain). Even if the local finite term were zero and return remainder summable, prefix costs x_u(1+u)^p relative to a/x_N with u growing. Thus neither an upper bound Ca/β_N nor a strict >1 exponent is supplied by the original comparator theorem. Increasing L or decreasing θ cannot be silently identified with a uniform constant after the chosen trajectory; the onset/delay is separate and no sign is available. The critical exponent cannot be quoted as 9/11 (that uses the wrong inverse coupling).

## 3. A rigorous same-original-law sufficient norm

Regular admitted U only for inverses. K=D^-1−1 is the actual native centered anti-Hermitian, chiral-odd matrix; p0 is the original vacuum Pfaffian. Define weighted row first-inverse budget on the same raw preweight history and exact original Z:

J_f=[p0 ||f |K|^(1/2)||²],
M_f(m)=[p0 ||f K (1+m²K†K)^(-1/2)||²].

Here bracket includes original gauge weight and auxiliary history before vacuum, divided by original Z. Set these budgets to zero on singular D; centered opposite two-field coefficient is separately zero there, so no divided Pfaffian. Matrix K normal; by positive spectral calculus, Tonelli and scalar ∫_0∞ s²/(1+m²s²) dm=πs/2,

J_f=(2/π)∫_0∞ M_f(m) dm.

For opposite centered rows f,g each original positive-height coefficient has magnitude bounded by p0 ||f E_c |K|^(1/2)|| ||g E_c |K|^(1/2)||, after exact charge covariance and unitary polar action; sum over distinct heights, then Cauchy in the original gauge expectation, gives full interior absolute spectral variation ≤√(J_f J_g). This remains true for arbitrary positive spectral partitions and bounded history multipliers. This is only the regular opposite pair subfamily; higher original centered words need the actual remaining-word positive source supplier including kernel saturation.

Probe (blob 90621c1d3cae139592526bc8cb0ccfd48105dca5) (1)(4) pays B−T whole-coordinate discrepancy over arbitrary positive bands; original #1302 Edges(4) third line proves this directly before integration. Therefore an actual uniform J_T bound on the literal comparison row would suffice for the simple opposite pair B,B interior variation as well (all actual F endpoint variations rapid). No change of law or physical row follows from replacing the comparison term in this precise telescope. The known Probe bounds are aΣ_e[P_s(e)]≤P_N. By actual centered complete pairs, with one selected retained B row and one microscopic opposite coordinate line e from the complete output subset in P_s(e), summing these gives M_B(0)≤P_N/a on regular strata. The sharper same-history scalar mass-running upper O(β_N/a) is an additional strengthened supplier, not inferred from unspecified P_N; it is the normalization suggested by Running(1) and earlier fixed-order mass tangent. Even granting it for T via separately justified paired F error, the trivial pointwise T norm bound implies

M_T(m) ≤ min(C β_N/a, C a N^(−δ) m^(−2)).

Integrating gives J_T≤C β_N^(1/2) N^(−δ/2), not uniform under proved δ<1. A sufficient true original source supplier is

M_T(a t/β_N)≤C(β_N/a)F(t),  t≥0,  ∫_0∞F(t)dt≤C,

or, with M_T(0)≤Cβ_N/a, just M_T(m)≤Ca/(β_N m²) for m≥a/β_N. Another sufficient supplier is actual mixed averaged row norm × weighted column mass tangent yielding bounded J by Cauchy; no generic operator norm or Gram lower alone suffices. Existing massive estimates with p_m/Z_m are not M_T: massive Pfaffian domination p_m≥p0 does not control ratio Z_m/Z_0 in this physical range. The integral above is a proof-only mass parameter of the original massless law, never a changed vacuum or physical trajectory.

The actual #1302 high absolute error and low-to-uncut convergence remain intact. Neither this stronger interior variation nor absolute low-to-zero follows. The strongest missing analytic ingredient for this stronger norm is a uniform **source-weighted first inverse** or a truly stronger equivalent same-original-law estimate; no arbitrary smooth frame or bare rank estimate substitutes for it. U08/U09 all-family scope and formal obligations remain open.
