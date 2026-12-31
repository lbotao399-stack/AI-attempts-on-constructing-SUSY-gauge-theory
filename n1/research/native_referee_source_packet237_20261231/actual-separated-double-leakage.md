# Separated chiral localized blocks: double leakage zero-like hybrid removal

This weakens the prior zero-like separated opposite-chirality condition (which used direct uniform one-tail norm, requiring leakage beyond a). Uses actual native overlap H=ΓD Hermitian exponential locality, low projection P, no pulse derivative/frame probability or co-location. The genuine spatial separation/leakage premise remains.

Let P=E_{c≤Cm} original native low, P=L_+⊕L_-⊕D_f orthogonal, L_± definite Γ signs (physical J-compatible), D_f diffuse actual pointwise cap a²P_N as in prior rank-free zero-like receiver. Write L=L_++L_-, δmix=||L H D_f||. Actual same-chirality H_{±±}=± compression D†D, hence norm O(m²). Assume actual raw spatial sets R_+,R_- separated by distance at least 3L_raw, no AP wrap ambiguity using actual torus distance, with
||(I−P_{R_±})L_±||≤ε_±.
This is a uniform localization assumption on whole chiral block, not merely separate basis vectors. Choose actual spin/color-blind scalar χ, 0≤χ≤1, equal1 on raw L_raw halo of R_+, equal0 on L_raw halo R_-, Lipschitz≤C/L_raw (distance cutoff on graph, smooth scalar slope). Actual H kernel exp locality and Schur row/column sums imply
||[χ,H]||≤C/L_raw,
||P_{R_+}[χ,H]|| + ||[χ,H]P_{R_-}|| ≤C exp(−c L_raw)
since χ is constant on each entire halo. No gauge comparison, no continuum approximation. Polynomial volume tails absorbed by exp spare via uniform counting.

## 1. Exact low equation + double leakage

Set Q_L=L_+ H L_- offdiagonal localized quaternion block. Literal Hχ+[χ,H]=χH gives
Q_L=L_+ H χ L_- + L_+[χ,H]L_- + L_+(1−χ) H L_-.
True P reduces H, so first/last ≤Cm ε_- and Cm ε_+ respectively (χP_R-=0, (1−χ)P_R+=0 and ||H L||≤Cm). Split both sides of commutator by spatial P_R± plus tails: all terms having at least one true support projection are exp-small by one-sided comm bounds; tail-tail ≤C ε_+ε_-/L_raw. Hence
||Q_L||≤C[m(ε_++ε_-)+ε_+ε_-/L_raw+exp(−cL_raw)].
This already improves previous bound O(ε_++ε_-) to product in non-low part, independent of localized dimension, no chiral scalar simplification.

Stronger exact matrix absorption: in first term insert reducing P=L_++L_-+D_f between H and χ. The same-chiral H_++ term ≤Cm² ε_-, D_f term ≤δmix ε_-, and offdiag term Q_L (L_- χ L_-) has norm≤||Q_L|| ε_-² since χ supported outside R_-. Similarly last term contributes same-chiral/D_f ≤(Cm²+δmix)ε_+, and (L_+(1−χ)L_+)Q_L ≤ε_+²||Q_L||. Therefore if ε_+²+ε_-²≤1/2, absorb exact operator term:
||Q_L||≤C[(m²+δmix)(ε_++ε_-)+ε_+ε_-/L_raw+exp(−cL_raw)].
No selected matrix entry or determinant approximation. Allows one leakage merely fixed small if other physical tiny and actual δmix physical-small. Γ same-chiral diagonal O(m²) then yields H_LL zero-like whenever RHS physical power >a.

## 2. Weaker coupling suffices for actual rank-free zero-like receiver

Previous peer-accepted arbitrary-rank zero-like receiver (U13-actual-rank-free-localized-zero-like-hybrid-top-removal-finite-diffuse-nuclear-dec31.md) assumed δmix≤P_N a² for convenience. Its actual proof only requires δmix≤P_N a^(1+κ) for some fixed κ>0: choose auxiliary height h=a^(1+γ') with 0<γ'<min(γ,κ), where ||H_LL||≤P_N a^(1+γ). Signed Sylvester ||E_{c≥h} L||≤C δmix/h≪1, injects high heights into diffuse subspace, high leakage error times /ρ physical rapid. All tiny×tiny terms use actual native diagonal K and fixed old rank Δ, mixed diffuse nuclear terms, and physical max-height weight (h/a)^p beats inverseρ for any p>0. No need exact height gap or L dimension cap. Thus the present double-leakage estimate directly applies whenever it yields physical zero-like block and true coupling with any >a exponent.

If R_± each contained in comparable subcritical cubic boxes of size O(a^-b) with b<2 (union of finitely many such boxes, comparable buffer halos), and both ε±≤P_N a^{e±} with fixed e±>0, then actual buffered coupling to D_f gives
δmix≤P_N[m a^(2−b/2)+m ε+ε a^(2−b/4)+exp(−c a^-b/4)], ε=max ε± (sum fixed chiral dimensions harmless).
Proof apply accepted smooth cutoff individually to each support box/union, L leakage outside union≤Cε, diffuse pointwise cap a², true exponential kernel. Every term has physical exponent strictly >1. For separated supports L_raw≥a^-σ fixed σ>0, product term exponent e_++e_-+σ; if only L_raw≥K log1/a take σ=0 and K large so exp tail physical power. Thus sufficient
e_+>0, e_->0, e_++e_-+σ>1.
In particular BOTH leakage exponents >1/2 suffice even with logarithmic separation, or larger physical raw buffer relaxes them further. Previous direct separated-block criterion required leakage beyond a in each sign. Stronger absorption also permits one leakage fixed small if actual δmix independently physical >a and product/L exponent>1. This is genuine larger class of weak-overlap separated localized hybrid configurations, including arbitrary localized rank, not proof that all modes admit such supports/leakage.

One may obtain supports from block mass dominance if actual block overlap tails and spatial separation are independently shown. Mere small histogram overlap does NOT guarantee a separated buffer with the required leakage; interleaved blocks and macroscopic tunneling may remain. All actual source conditions of diffuse/nuclear receiver retained, no full U1 score.

## 3. Same absorption on macro-separated DIFFUSE chiral pair gives deterministic tiny-vs-nonzero gap with only residual leakage

The exact matrix identity in §1 does not assume localization of the two sign blocks, only genuine native low P, sign-compatible orthogonal decomposition and spatial support/leakage. Apply it instead to D_{f,+},D_{f,-}, with OTHER low L as remainder (coupling δmix). Suppose actual diffuse opposite chiral line(s) are supported up to leakage ε_± in two physical macroscopically separated regions (raw buffer L_raw≥c/a), ε_+²+ε_-²≤1/2. Then exact absorption gives
||H_{D_+ D_-}||≤C[(m²+δmix)(ε_++ε_-)+a ε_+ε_-+exp(−c/a)].
If actual δmix/m→0 and ε_+ε_-=o(ρ), e.g. each ε_±≤ρ^{0.6}, diffuse block norm o(m) including same-chiral GW O(m²). This needs only residual leakage, not physical-power localization exponents, because separation is macroscopic. If actual localized block abs spectrum bounded below c m (nonzero near-mass branch), then blocks deterministically separated at order m, actual native spectral recovery error O(δmix/m) rapid if coupling physical >a. Standard localized/diffuse independent-cell deterministic separation applies, with no co-location, rank derivative or flow source. If localized block also has tiny components, split fixed/slow localized abs spectrum across fixed band below c m using a gap grid (and keep tiny cluster with diffuse); all desired native heights comparable m outside tiny cluster paid by same separation, below-o(m) heights need separate submass receiver. If both blocks satisfy stronger submass bound u/m≤ρ^γ, prior actual submass external odd receiver may pay for γ>(1−p)/(1+p) under its retained source conditions; no generic all-height claim. Actual macro separation and ε-product=oρ remain hypotheses, not inferred from weak block overlap alone.
