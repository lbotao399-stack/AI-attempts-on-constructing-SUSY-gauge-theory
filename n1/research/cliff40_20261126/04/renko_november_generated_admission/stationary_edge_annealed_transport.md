# Actual stationary-edge annealed joint transport: fixed spatial exponent, but no path iteration

Issue #138/C15, PR274 immutable input 8e93f8c83333357e700aa3b39d17acf048abc8ce. Human operator Renko6626, OpenAI ChatGPT Dot independent math. Original first bare elementary L=3, W=0, V=I, fixed J,L',p>0, exact Branches receipt with fixed positive cutoffs, real signed |m|≤1/108 intersected with stricter stage admission, original forest and AP arithmetic. No GH writes. This note is a genuinely annealed improvement of the previous good-collar *conditional* result; it neither asserts worst-exterior transport nor all-distance covariance.

## 1. Actual prior receipts and stationary test pair

Read exact files at the input head under n1/research/cliff40_20261126/04/renko_november_generated_admission/: good_collar_joint_transport.md (H), (E), (B), §4; complement_block_response.md (9),(12),(17),(18),(22); far_distance_mass_tail.md Part A C1–C11; posterior_mass_alarm_shell.md (1),(9); pinned_chart_mass_covariance.md (5)–(9); localized_pinned_mass_covariance.md (2)–(6). Source provenance: October 3456e5e75cf8d4cd558955a5c7638fba2d68f464 YM/RG/Block.lean33–72, Patch.lean99–184 and Branch/Covariant56–67, W5 a901387556ac578738baa8c5e0c5360bcc865656 compact gap and positive oriented Pf, PR208 3cae3ae77c5606b1be91e309bfd443b83778d612 coarse_lift_reference §2 exact all-tag comparator. Retain original theta,A0,B0 and local X and thresholds of alarm shell, s0 from chart, alpha=log(1+γ/16), R(t) and K0',K1' from the tiny held exterior alarm (B). All constants below depend only on the fixed stage.

Use actual joint auxiliary-uniform posterior μ on full cell states z, exactly density f_m(U)e^{-βS(U,u)} relative to free-link Haar and product uniforms, with its original positive normalization. Every conditional kernel K_A^w is the actual complete conditional given exterior, including full ambient Pf and tags generated from their own field/uniforms. To test a single cell j, sample the common exterior η from μ_{j^c}, then independently sample Z_j,Z'_j from K_{\{j\}}^η. Thus Z,Z' both have law μ, agree on j^c, and are conditionally iid on j. The positive compact-field weight is a density with respect to non-atomic product base measure at j (there are 3L⁴+1 free link origins per block plus assigned uniforms), hence Z_j≠Z'_j almost surely. This is the actual stationary single-cell heat-bath edge law, not a hypothetical pair whose marginals happen to be stationary.

For j outside A and 0≤ω<s≤s0, define the annealed expected optimal cost
  c̄_A(j;ω)=E_{Z,Z'} [ inf_{Q∈Cpl(K_A^{Z_{A^c}},K_A^{Z'_{A^c}})} E_Q Σ_{i∈A}e^{ωd_1(i,j)}1_{z_i≠z'_i} ].
The infimum is *inside* the expectation, no supremum over exterior. The good-collar (H) coupling is measurable as established there. For unrestricted kernels a measurable version of minimum or arbitrarily near-minimum suffices: cell spaces are finite compact products of SU(2) and [0,1], the Hamming cost is bounded lsc, the conditional kernels are Borel by explicit positive integrals, and the fiber sets of couplings are compact with Borel graph (marginal maps continuous). The value function/argmin graph are Borel by measurable minimization for compact-valued Borel correspondences and bounded lsc costs; a Borel selector exists by compact-section measurable selection. Alternatively, the explicit piecewise constructions below use measurable chart couplings, maximal full-kernel couplings (positive densities), and independent remainder couplings, which gives the same upper directly without requiring a minimizing selector.

## 2. Paying actual rough collars in the stationary edge average

Let h be the fixed good principal cube half-width, t_h=4sin²(h/2)>0 its sufficient cell mass threshold. Set R_*≥max(R(t_h),r0) in periodic max distance, with r0 containing all complete reverse stencil reads of interior link origins AND assigned interior uniforms. Choose fixed ε>0 with ε<t_h and ε(2R(t_h)+1)^4≤θ t_h/2. If held exterior has X_x≤ε at every x∈C_A:=Q_{R_*}(A)\A, then (E) of tiny-exterior alarm holds for every marked x∈A, and every complete stencil of the restricted law is good. Indeed X mass below t_h bounds each free-link angle <h. The original (B), uniformly in the held uniforms and then integrated over their actual conditional law, yields
  K_A^w(G_A^c)≤v exp(−b_h β), v=|A|, b_h=t_h/(2K1'), provided β t_h≥2K0'.
Here G_A is the exact common principal cube event. No assumption that unrestricted interior uniform variables were independent is used; their clean product law holds only under the cube restriction.

The unconditional original alarm (9) at threshold ε gives μ(X_x>ε)≤exp(−b_e β), b_e=ε/(2K1), for β ε≥2K0. Since each of Z,Z' individually has law μ, the event E_A that BOTH held exteriors obey the tiny collar has failure probability at most 2|C_A|exp(−b_e β). There is no independence assertion between collars, between Z and Z', or between this event and their j values. This is precisely why the estimate is currently annealed.

On E_A, write each unrestricted kernel as mass (1−δ_w) times its actual restricted good cube law plus δ_w times its actual conditional complement, δ_w≤v exp(−b_h β). Couple the common mass min(1−δ_w,1−δ_w') using the established good-collar joint coupling, and couple the remaining normalized marginals by any product coupling. The additional expected weighted Hamming cost is at most (δ_w+δ_w')v exp(ω(D_A+r)), where r=d_1(j,A), D_A=diam_1(A), since every interior i obeys d_1(i,j)≤D_A+r. On E_A^c use the trivial full-block cost. It follows, uniformly in j, that
  c̄_A(j;ω)≤C_g β 1_{r≤r0} + C_f e^{-τr}1_{r>r0}
                 + δ_A v exp[ω(D_A+r)],                 (A)
  δ_A=2|C_A|e^{-b_e β}+2v e^{-b_h β}, τ=(2α−s)/2,
using (H) of good_collar_joint_transport and its pure-Pf far refinement: for r>r0, no mixed finite-range gauge term touches varying exterior j and the only mixed derivative is full compact Pf. If j is still nominally in A+ but beyond every complete stencil touching A, same pure-Pf proof applies; conservatively enlarge r0 once so all stencils' diameters and defined immediate collar are covered. All good-cube bounds are uniform for 0≤ω≤s/2 by their explicit spare exponential sums V_{2(s−ω)}≤V_s, with constants C_g,C_f chosen accordingly. No new estimate for raw rough conditional kernels was invoked here except the trivial cost.

For d∞(j,A)>q≥r0 retain unrestricted original far tail (22) directly (no good event):
  Σ_{translations A:d∞(j,A)>q} c̄_A(j;ω)
       ≤C_P v² e^{ωD_A} V_{(2α−ω)/2} e^{−(2α−ω)q/2}.     (B)
It follows from the original deterministic normalized Pf oscillation and full-block maximal coupling and holds also after stationary averaging. One can use either (A) or (B) without comparing their normalizers.

## 3. Sum translations with actual finite-period geometry and fixed positive exponent

Let β sufficiently large, l=ceil(Kβ) with K≥1 fixed later. For a four-dimensional rectangular periodic torus with coordinate periods n_μ, take A as product of consecutive coordinate intervals of lengths l_μ=min(l,n_μ), and take all translations as a multiset indexed by all N torus cells. Thus v=Π l_μ≤l⁴, every cell lies in exactly v translated blocks by translation counting, even if labels represent identical saturated blocks, and D_A≤4(l−1). On a fully saturated torus all blocks contain j, no influence sum is needed and each label couples identical full conditional kernel. This supplies a finite-size fallback without asking for tori larger than l. If some coordinate is saturated it contributes no exterior factor.

For nonnegative integer k, the number of translations with d∞(j,A)≤k is N_k=Π_μ min(n_μ,l_μ+2k). In particular N_0=v. Each unsaturated factor is bounded by l(1+2k/l) and its normalized increment from k−1 is at most 2/l; saturated factors are 1 with zero increment. Telescoping the product yields
  N_k−N_{k−1}≤(8v/l)(1+2k/l)^3, k≥1.             (C)
This also proves N_k≤v(1+2k/l)^4; it includes all wraps and collisions of equivalent multiset labels. Since d1≥d∞, the near good part of (A) summed over d∞≤q costs at most
  (C_g β/v) # {A:j∉A, d1(j,A)≤r0}
  ≤ (8 C_g β/l) Σ_{k=1}^{r0}(1+2k)^3,
when expressed after division by v. The far good part (A), even summing all k≥1, has normalized cost ≤(8 C_f/l)Σ_{k≥1}(1+2k)^3 e^{-τk}. Denote fixed constants C0,C1 for these sums. (The indicator r>r0 can be dropped for this upper.) Thus no factor of q multiplies the O(β) response: only finitely many near geometric shells pay that cost.

For the rough term choose q=l (at large β this is ≥r0). For all d∞≤l, r=d1≤4l, N_l≤3⁴v≤81l⁴. Collar size≤Π min(n_μ,l_μ+2R_*)≤(l+2R_*)⁴. With b=min(b_e,b_h)>0,
  δ_A ≤4(l+2R_*)⁴ e^{-bβ}.
After dividing by v the rough contribution to the near sum is bounded by
  324 l⁴(l+2R_*)⁴ exp(8ωl−bβ).
The pure-Pf unrestricted far tail (B) normalized by v is at most
  C_P l⁴ V_{(2α−ω)/2} exp([4ω−(2α−ω)/2]l).
Choose K≥max(1,8C0), then fix any
  0<ω≤min(s/2, α/16, b/[16(K+1)]).
Because l≤(K+1)β for β≥1, the rough exponent is ≤−bβ/2, and far exponent ≤−α l/2 (indeed 4ω−(2α−ω)/2≤−23α/32). All costs besides C0β/l tend to zero at late β, uniformly in all eligible periodic rectangles. Thus after increasing a fixed β threshold,
  Σ_{A:j∉A} c̄_A(j;ω) ≤ v/2,                            (D)
uniformly for j and all allowed tori/masses. Here ω is positive and **fixed across β**, although very small and not an assertion that it exceeds a prescribed native source weight. The prior sufficient-bound scale conflict was avoided only in this actual annealed edge average by using the exponentially localized **good-cube** response on the overwhelmingly likely tiny exterior, plus rough event price and worst raw Pf far tail. For unweighted stationary edge test or arbitrary fixed anchor weighted Hamming metric, each update block containing j has identical exterior and can remove the single existing difference by identical sampling. All other blocks keep j and generate expected added cost at most c̄_A(j;ω) times the existing weight at j since w_i/w_j≤e^{ωd1(i,j)}. Choosing translation label uniformly gives verified one-step expected weighted distance ≤(1−v/(2N))w_j **for the specified initial stationary one-cell Gibbs pair**, with both updated marginals again μ.

## 4. Exact missing inequality for iteration and mass correlations

After the one-step coupling the pair is generally neither identical off one cell nor conditionally iid at one cell, even though both marginals still μ. Applying (D) to it would be a quantifier error. In particular, to path-decompose arbitrary differing pair into one-cell hybrids one uses intermediate configurations that generally do not have original stationary marginals, and whose bad collar probabilities need not be the actual μ alarm probabilities (9).

The precise missing input could be a cost bound of the type (D) integrated against each disagreement-conditioned hybrid boundary law occurring in a path coupling, with the contribution controlled proportionally to the probability of that disagreement. Another sufficient strategy is a single simultaneous coupling for arbitrary pair laws with marginals μ and expected birth cost bounded by (1−δ)v times their weighted expected disagreement, or a suitable verified Dirichlet-form gradient estimate. Neither follows solely from (D). An unconditional alarm bound only gives P(bad collar ∩ disagreement at j)≤min(P(bad collar),P(disagree j)), not P(bad collar)*P(disagree j); when the disagreement is rare and concentrated on bad collars, dividing by its probability destroys smallness. This is a precise gap in a proposed proof, not a physical claim that such concentration necessarily occurs in the original coupled dynamics.

There is a legitimate stationary Efron–Stein edge identity: for bounded F,
  E_{Z,Z'}|F(Z)−F(Z')|²=2 E_μ Var(F | Z_{j^c})
(using absolute square/variance for complex F). Thus the edge law used here matches the ordinary single-site Dirichlet form, but the estimate of E|P F(Z)−P F(Z')| through the constructed coupling controls it by **global coordinate oscillations** of F, not those original stationary Dirichlet energies. Applying this estimate repeatedly to evolving F would need a uniform oscillation bound for the transition from arbitrary initial configurations, or a stable stronger norm and a domination of every hybrid by stationary edge laws. No such stability is proved. We therefore do not infer spectral gap, approximate tensorization, all-distance covariance, original mass β^-2 exponent, common complex source support, or C15 closure.

## Verification boundary

This is a written conditional/annealed theorem, all actual probability and derivative inputs from the cited source pins; no numerical physical integration, Lean theorem, or independent external review claimed. Independent review requested. In particular neither (D) nor the stationary one-step contraction is a worst-exterior coupling statement.


An independent exact integer shell census was executed in the available JavaScript runtime (all products below <2^53); it checks the actual periodic count inequalities, not a physical probability law or analytic theorem:

```js
let count=0,shell=0,full=0;
for(let l=1;l<=5;l++)for(let a=1;a<=7;a++)for(let b=1;b<=7;b++)
for(let c=1;c<=5;c++)for(let d=1;d<=4;d++){
  let n=[a,b,c,d],len=n.map(x=>Math.min(x,l)),v=len.reduce((p,x)=>p*x,1);
  let Ns=k=>n.reduce((p,x,i)=>p*Math.min(x,len[i]+2*k),1);
  for(let k=0;k<=6;k++){
    let m=Ns(k);
    if(m*l**4>v*(l+2*k)**4)throw Error("ball"); count++;
    if(k){if((m-Ns(k-1))*l**4>8*v*(l+2*k)**3)throw Error("shell");shell++}
  }
  if(v===n.reduce((p,x)=>p*x,1)){if(Ns(6)!==v)throw Error("full");full++}
}
console.log({count,shell,full});
```
Observed: {count:34300, shell:29400, full:854}, all PASS. No native deployment or Lean toolchain invoked this wake.


## Lean scalar/finite verification supplement

`StationaryEdgeAnnealed.lean` exact SHA-256 e7f223eabcdef4a0537fd1d190a448b9ebfc1cd6f820ec31485dcfafc74dbaf1. Actual available Lean 4.36.0 / Mathlib 4.36 environment: `lake env lean --stdin -DwarningAsError=true` on exact source, exit 0, no warnings. Eight declarations print only [propext, Classical.choice, Quot.sound]: normalized_factor, normalized_increment, shell_product, shell_coefficient, rough_exponent, far_exponent, anchor_weight, one_step. The two min-factor lemmas include finite saturation, shell_product telescopes four bounded factors, rough/far exponents are fixed scalar inequalities, anchor_weight and one_step prove the algebra of the stationary single-edge expected bound. None proves the analytic actual conditional response, measurable selection, stationary law identities, continuum integrals, covariance decay or any path iteration. No GH/native dispatch.
