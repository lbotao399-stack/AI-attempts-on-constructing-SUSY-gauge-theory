# Actual unintegrated rectangular gap: native low-span leakage and full-chain receiver
Signed /root/b7_group. Research only. Exact finite-dimensional extension of B1 7caec4b8 actual Rectangular/Words receiver. It requires genuine pure unintegrated input/output at each source step and the actual matching augmented gap; no substitute stationary reference, no physical law or grade. This is a quantitative propagation receiver, not a proof that the required source conditions hold along selected interacting histories.

## 1. Literal pure transfer and deterministic adjacent low-span leakage
At a source step where the input exact occupied projection P produces a true invertible half-overlap D, let K=(1−D)D^-1 be its native odd skew-Hermitian Cayley covariance, as in B1 §3. Let S be the same actual rectangular retained row and K'=S K S† the literal pure unintegrated normalized centered output covariance (actual nonzero empty source only). This is the source premise of B1 §3 and not asserted after integrating Regions/Connected. Both K,K' are normal skew-Hermitian; D'=(I+K')^-1 is the corresponding output half-overlap with |D'|=(I+|K'|²)^-1/2. Native E_h=1_{|D|≤h}, 0<b≤h<1, E_b⊂E_h true whole tied heights. By B1 7caec §1–2, actual min singular of S_E=S|E_h at least g_h>0, if the genuine same augmented A has gap γ relative to THIS input. Exact normalized graph J_B allowed only for the corresponding true P.

Write S_E=U G^1/2, G=S_E†S_E≥g_h² I, U isometric from E_h into coarse output. On E_h the covariance K_h is invertible (h<1 and original input D invertible) and preserves each native E_b, with ||K_h^-1 E_b||≤b/sqrt(1−b²). For each v∈E_b, set the actual algebraic coarse test vector
    w(v)=U G^-1/2 K_h^-1 v .
Then S_E† w=K_h^-1 v and exact S_E K_h S_E† w = S v. No commutation G with K required. Decompose K'=S_E K_h S_E†+K'_H with native high K'_H=S(1−E_h)K(1−E_h)S†, ||K'_H||≤||S||²/h. For native output threshold 0<b'<1, E'_{b'}=1_{|D'|≤b'}, set R'=sqrt(1−b'^2)/b'. Normality and exact spectral relation give ||(1−E'_{b'}) K'||≤R'. Therefore
    ||(1−E'_{b'}) S v||
      ≤ ||(1−E'_{b'})(K'−K'_H)w(v)||
      ≤ [b/(g_h sqrt(1−b²))] [R'+||S||²/h] ||v||.       (1)
This is a genuine IMAGE-SPAN leakage bound, not only rank count, with no spacing between distinct native heights or arbitrary pairing of eigenvectors. It is uniform over the full input E_b. It does not require output rank equality. If input D singular the inverse step here is not permitted as written; use the original undivided source there and do not infer (1). If a more general positive-mass K' loses normality, one can bound left singular projector, but that is NOT identified with original output native D' by this proof.

## 2. Normalize actual scalar row; quantify what A gap would be needed
Let S_i=τ_i C_i on a finite consecutive genuine pure history, actual scalar τ_i>0, and assume actual normalized C_i contraction (original literal whole-cell Isometry and true counting when the SAME measured map is used; no replacing S by an independently modified map). On E_i=E_{b_i} let lower ||C_i v||≥l_i||v|| from B1:
    l_i = max(0, [sqrt(γ_i²(1−b_i²)−b_i²)−||S_i||b_i]/τ_i )
when real, or zero if not real. Any independently supplied sharper same-map lower allowed. For h_i≥b_i with actual gap giving g_{h_i}, (1) supplies leakage ℓ_i of normalized C_i from E_i to next true native E_{i−1}=E'_{b_{i−1}}, bounded by
    ℓ_i ≤ min(1, b_i[ sqrt(1−b_{i−1}²)/b_{i−1}+||S_i||²/h_i]
                  /(τ_i g_{h_i} sqrt(1−b_i²)) ).
For instance if γ_i≥τ_i(1−δ_i) on actual pure input and b_i/τ_i≪1, fixed bounded scalar τ_i (fixed ratio at a held stage), then 1−l_i²≤C(δ_i+b_i/τ_i+(b_i/τ_i)²) on the favorable small range. A gap merely g_i comparable τ_i with a fixed factor less than one is NOT an O(1/β_i) squared-loss bound. Nothing in B1 proves this relative near-one actual gap from the stationary own-reference gap.

## 3. Full native original chain vs projected chain, no accumulative misidentification
Let finite chain run i=N,N−1,…,j+1 with the actual normalized consecutive matrices C_i. Denote E_i actual native projections on their own spaces, and start v∈E_N. Put L_i=E_{i−1} C_i E_i. Genuine Pythagoras on this input gives
    ||L_i v||²=||C_i v||²−||(1−E_{i−1})C_i v||²
              ≥(l_i²−ℓ_i²)||v||².
Use a positive lower only when l_i>ℓ_i. The product of these lower bounds holds on the projected chain since each output belongs to E_{i−1}. Exact telescoping of full-minus-projected product, retaining the true prefix projected and suffix full on each changed factor, bounds on E_N
    ||C_{j+1}…C_N−L_{j+1}…L_N|| ≤ Σ_{i=j+1}^N ℓ_i,
because each projected prefix has range in E_i, later matrices are contractions and C_i−L_i=(1−E_{i−1})C_i on that range. Hence
    s_min((C_{j+1}…C_N)|E_N)
       ≥ [ ∏_{i=j+1}^N sqrt(l_i²−ℓ_i²) − Σ_{i=j+1}^N ℓ_i ]_+ .   (2)
This is a deterministic exact full-original-span propagation inequality; no successive arbitrary low-space refit and no assuming earlier projection remains literal. Restore the product ∏τ_i for physical unnormalized row; charge conventions and actual seams remain in each matrix. If ∑(1−l_i²+ℓ_i²)≤small constant×log x_N and each loss term≤1/2, product has lower exp(−∑(1−l_i²+ℓ_i²)). If additionally ∑ℓ_i less than half this product, full original low observation min has the corresponding polynomial floor. All such numerical hypotheses must be provided by actual source scales; (1) does not prove them at arbitrary depth. In fact its R' term asks for cutoff separation beyond b_i/τ_i² when ℓ_i small. Naively repeating fixed-factor separation at N−j steps can lose exponentially, and cannot be declared subpower on original ρ schedule.

## 4. What has and has not propagated
This exact result binds whole low span via actual unintegrated rectangular gap plus literal source pullback to the next actual pure covariance, not stationary reference equality. It would connect actual bounded gap and summable low leakage if those were available on the same conditional histories. At a generic original RG step the fitted stationary graph is not the actual conditional pure pushed state; outgoing integrated E/K and repaired rank-changing components do not satisfy the unintegrated pure replacement K'=SKS† merely by selecting matched numerical coupling/wave. Also actual normalized C may be the specially modified Isometry row while rectangular S is unmodified; this receiver does not silently identify them. Actual relative gap, summability of leakage and singular/kernel cases, or an actual alternative whole composed augmented gap/one-shot estimate remain necessary. No global spectrum/visibility, no source probability, no U08/U09 grade.
