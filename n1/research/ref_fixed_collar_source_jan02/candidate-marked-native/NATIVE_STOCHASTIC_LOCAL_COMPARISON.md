# Actual native stochastic kernel: a local quantitative comparison

Status: mathematical source derivations and explicit finite bounds. This does not identify native stochastic RG with deterministic Paper.Step06, does not close a scoring gate, and is not a claim of a uniform fermion reconstruction bound. No native full replay for the new Lean candidates yet.

## 1. Conditional noise moment for the actual native kernel

Actual source `YM/RG/Block.lean` defines, for a selected StepData S and actual real beta,

    density(beta,U,V) = sum_t likelihood(U,t) * noise(beta,prediction(U,t),V),
    noise(beta,Q,V) = product_b penaltyWeight(beta,V_b Q_b^{-1}) / penaltyZ(beta),
    penaltyWeight(beta,g) = exp(-beta * S.kernel.penalty * price(g)).

`chosen`, `noise_mass`, and `isKernel` establish the actual normalized finite tag mixture and product Haar noise. `KernelChoices.penalty_pos` is a true input of S. Use t = beta*S.kernel.penalty > 0, not a different temperature or smooth collar; the following noise moment uses the full native penalty law, not the microscopic fixed collar.

For SU(2), write g=[[a,b],[-conj b,conj a]] where |a|²+|b|²=1. Haar corresponds to the uniform sphere S³: left multiplication of unit quaternions preserves the Euclidean sphere measure and uniqueness of normalized Haar identifies it. The real first coordinate x=Re a has density (2/pi)sqrt(1-x²) on [-1,1]. Thus r=price(g)=1-x has density (2/pi)sqrt(r(2-r)) on [0,2]. This is actual normalized `Gauge.price` in fundamental dimension two. `Gauge.chord_price` gives chord²=2r (Frobenius/sqrt(2) equals op-norm chord specifically for SU(2), independently verified earlier).

Under the actual one-bond normalized noise law, set Z_t=integral_0^2 e^{-tr} sqrt(r(2-r)) dr, dropping only the common Haar factor. Differentiate

    f(r)=r^(3/2) sqrt(2-r) e^{-tr}.

Both endpoints vanish, and the derivative is integrable at the upper endpoint. Integration by parts on [delta,2-delta], followed by delta→0, gives

    0 = (3/2) Z_t - (1/2) integral_0^2 r^(3/2)/sqrt(2-r) e^{-tr} dr
        - t integral_0^2 r sqrt(r(2-r)) e^{-tr} dr.

The second term has a nonnegative integral. Consequently E[r] <= 3/(2t) exactly, and by Cauchy-Schwarz E[chord] <= sqrt(3/t). No uniform positive lower bound on Z_t is used. The bound is uniform in the prediction Q, because Haar right translation takes V_b Q_b^{-1} to the same group element g. For any local gauge-only scalar/FC coefficient f(V), assume separately specified link Lipschitz constants L_b on a finite link set B0, in the normalized chord metric, with f unaffected by other links. Replacing one link at a time gives

    |E_noise(Q) f(V) - f(Q)| <= sqrt(3/t) sum_{b in B0} L_b.

The identical estimate after averaging actual normalized tags is

    |E_density(U) f(V) - sum_t likelihood(U,t) f(prediction(U,t))|
      <= sqrt(3/t) sum_{b in B0} L_b.

This is uniform in the number of unused links, and involves no probability from another kernel. It does **not** apply automatically to a full marked quantum read involving the repaired Loom or fermion fire matrix: their local Lipschitz/expansion estimates are separate. For the literal scalar strength coefficient, |Tr(sigma_a U_p)/(2i)|<=1 and each of the four plaquette link Lipschitz constants is <=1 in op chord, by telescoping unitary products and |Tr A|<=2||A||. Multiplying marked coefficients uses the finite product telescoping bound, with the other factors' actual sup norms and the true renormalization matrices. The operator bound for the literal normal Fine map remains the separate factorial degree estimate.

At every finite t, the noise density is strictly positive on the compact group, and Haar gives positive measure to nonempty open sets. For fixed fine U, at least one likelihood is positive because the tag sum is one. Therefore any nonzero continuous nonnegative function away from one coarse field has strictly positive native expectation. In particular the squared chord distance of one link to its deterministic blockGauge value has native expectation >0 and deterministic pushforward expectation zero. This gives a strict nonidentity even on flat U at finite beta. The difference can vanish in a weak-noise limit; it is not an equality of the finite kernels.

## 2. Actual prediction vs a straight rooted transporter

The actual native patch has radius R=(J+3)L and points in [-R,R]^4, with weighted predictor on a J-fold convolution (`Patch.weight_sum`, `weight_nonneg`). The two frame branches are `selected U` (normalized center=1, minimizing `score`) and normalized axial path from a tag root. The two prediction branches are `best Y` minimizing weighted bondCost, and one connector Y r drawn with its actual weight. No lower bound on a tag or individual convolution weight is needed.

Write d(a,b)=chord(a b^{-1}); by unitary bi-invariance and `Gauge.chord_triangle`, this is a metric. If each connector Y_x satisfies d(Y_x,Q0)<=D, then every fallback predictor is within D of Q0. For the minimizing branch best, use chord²=2price and the exact competitor Q0:

    sum_x w_x d(Y_x,best)^2 <= sum_x w_x d(Y_x,Q0)^2 <= D².

For every x, d(best,Q0)^2 <= 2d(Y_x,best)^2+2D²; average using sum w_x=1 to obtain d(best,Q0)<=2D. This bound uses the actual minimizer without uniqueness as an extra quantitative hypothesis, and no weight floor.

Here is an explicit sufficient weak-plaquette condition for all connectors touching a chosen coarse link. Work in the universal cover from that link's root y; bound the native fundamental plaquette chord by eps on the box of radius 20R+2L+2 centered at y. The extra box contains both source and destination full patches, every axial/center route, and every straight connector path. For equal-endpoint paths of lengths m,n starting at a point in either patch, sorting perpendicular signed steps into a common axis order (then canceling adjacent inverse steps) uses at most m(m-1)/2+n(n-1)/2 plaquette swaps. Each swap changes the group transporter by a conjugated plaquette or its inverse; all prefix coordinates are at coordinate distance at most the corresponding path length from start. Thus every touched plaquette lies in the declared box, and d(path1,path2)<=4(m²+n²)eps is a conservative bound. This is also the exact global source `Cube.near_hop` via `Cube.near_walk` (global Covered premise); the local-box argument proves its finite-path restriction by the same swaps and does not apply the global lemma to a merely local hypothesis.

All center-to-point routes have length <=4R; any point-to-point route length <=8R. The fixed center-axial competitor h0(x)=travel(center→x) thus has residual via(h0,U,x,y,order) bounded by δ0=4[(12R)^2+(4R)^2]eps=640R² eps. The true selected frame score is at most δ0²/2. The score is an average of |Points|²*|Order| nonnegative costs, so every individual residual chord is at most sqrt(M)δ0, with M=|Points|²*|Order|. In particular the true selected h(x) differs from the chosen center-axial transporter by no more than sqrt(M)δ0 (take the residual from center to x). For the normalized fallback axial frame, compare root→x with root→center→x, each length at most 8R; the error is at most 512R² eps. Thus a common frame deviation bound sqrt(M)δ0 covers every actual tag and both branches, including the minimizer case on the precise support where it is used.

For an actual connector, replacing the two frames by center routes costs at most twice that frame bound. The remaining transport from current root through the offset x and x+L i to the next root has length <=8R+L and compares to the direct root straight length L. Therefore

    D <= [2 sqrt(M)*640R² + 4((8R+L)^2+L²)] eps

for every actual connector of the given link. This establishes d(prediction,Q0)<=2D on the local weak condition with the stated complete support. For local f on B0 coarse links satisfying these local conditions, the preceding conditional noise estimate becomes

    |E_density(U)f(V)-f(Q0)| <= [2D + sqrt(3/t)] sum_{b in B0} L_b

(using a common eps, or sum edge-specific errors). This is a genuine gauge-only estimate, not a bound on the native fermion reconstruction.

## 3. When can Paper.Step06 be compared?

Paper.Transport.blockGauge is **fixed ratio 3** and centerSite(y)=3*y on the doubled gauge lattice, matching native Ratio.embed only at L=3 with the same coordinate convention. Its deterministic output is quaternion polar of the sum of 81 crossing transport paths, with a straight fallback only if that sum vanishes. For compatible L=3, apply the same finite path comparison to its actual `crossing i d` paths (complete support includes every crossing path). The actual `crossing` is `toCell 1 d ++ replicate 3 ++ back(toCell 1 d)`; each toCell 1 has at most four steps, so M_lit≤11 and δ_lit=4(11²+3²)eps=520 eps. Each crossing transport is within δ_lit of the straight root transporter. The normalized quaternion average A is therefore within δ_lit of that transporter. If δ_lit<1, A≠0, so its exact polar unit g satisfies d(g,Q0)<=2δ_lit by the reverse triangle inequality for quaternion norm. This is the actual deterministic blockGauge, not a new averaged kernel. Hence the native gauge-only conditional expectation differs from the deterministic literal blockGauge read by no more than (2D+2δ_lit+sqrt(3/t)) sum L_b on the same weak local support. For generic odd L≠3 only the straight/prediction estimate above is claimed, not a Step06 comparison. A fixed smooth microscopic collar does not force eps→0 at the running scale; the rare/large field sectors must be handled separately before using this estimate in any continuum limit.

## 4. Quantitative native fermion coefficient reconstruction, scoped to the actual relative carrier

Actual `Spire.City.shuttle.1` provides `Paige.proxyZ`, grounded in `Sedge.Forward.perch`, for **every ordered relative-CAR word** on the guarded chosen gauge `x=(seine W V,V)`. It is not a deterministic `blockGluino` substitution. Let P=foal on the fine repaired field, B=wh on the coarse reference, W,V=ticketT±, K=pine plus, Y=pine minus, and f=patchQ G. The genuine relative letters are `cry P (true,i)=hideF P i` and `cry P (false,i)=seekF P i`. Native formula is

    s * pailL (effectK W (acts (rollC (cry P) l) p))
      = t * acts (exp(dg(summit f (laneP B W K))))
          (sum_{c in claps l} invest( clair(f,.,K,Y), q, chordP(P,B,W,V,K,Y), c)),

where s is the actual fire normalization, t=exp(altar) is its actual amplitude, and p=graft, q=changeM of the corresponding coarse repaired field. No fitted phase or extra vacuum factor. Native `tuneup` gives

    clair(f,(hole,i),K,Y) = sum_z K[i,f(z)] cry(coarseP,(hole,z)),
    clair(f,(particle,i),K,Y) = sum_z conj(Y[i,f(z)]) cry(coarseP,(particle,z)).

The native claps enumerates all partial pairings and residual ordered words, with signs from its actual cpos and `offer`. Its recurrence appends to each previous term either one uncontracted letter or a contraction with one residual letter; for k input letters it contains at most k! terms (repetitions remain distinct). If A is a bound for **actual weighted row sums** of K and Y, say sup_i sum_z exp(κ distance(i,f(z))) |K[i,f(z)]| and likewise Y, and D is a bound for exp(κ distance(i,j)) |chordP(i,j)|, then for each ordered k-word the absolute sum of reconstructed coefficient products, including these weights, is <= k! max(1,A,sqrt(D))^k. Each surviving letter contributes one row sum factor; each contracted pair contributes one contact factor; 2*#pairs + #survivors = k. This is a bound on the relative operator coefficients with the exact outer Gaussian and scalar factors left untouched. It is valid for coincident and arbitrary signs, including zero contacts. A matrix row norm on actual K,Y, not ℓ1 invariance under unitary, enters here. For locality this weights the actual source-to-output paths and removed-pair links; it is not yet a connected-support decay norm for the full interacting source.

There is actual native evidence for these kernel norms: `Peaks.Lintel.pine_funds` gives `Save L true false (pine...)` (and the corresponding other chirality) at the native legal domain. `Save` is an existential positive-radius, positive-exponent and finite-constant `Tax`, and `Tax` is the actual `Crown` at the corresponding shape and lower side. Native `chordP` is a finite matrix contraction of `dull` with K/Y and depends on `collar` and laneP, so a weighted product algebra estimate needs the *same* Crown norm and legal domain for all participating matrices, then entrywise decay (not simply unweighted Hilbert norm). This is a specific next supplier to close; the above A,D inequality does not assert it has already been discharged uniformly for every selected marked source.

**The indispensable relative-state bridge.** The p in `proxyZ` is `graft` on x.1=`seine G F q d (A'W) (A V)`. Actual `Scree.carrier` feeds `cartsL denZ R' P A' W` on the original fine repaired field. `Skye.seine` includes physical `portU`, not just a gauge transform; these are different kets. One can always expand the actual original ket around p without dividing by an overlap: let P=U cutM(s) U†, p unit `Sea(P)`; p is a scalar of modulus one times wedge(U,s). For every occupancy subset t, apply the transformed removal operators on s\\t and creation operators on t\\s in a fixed order, producing a unit phase multiple of wedge(U,t). This is a complete orthonormal basis, including when the original state's scalar overlap with p is zero. The old/source ket coefficients are simply its inner products with those basis kets, not ratios. Every such U-column excitation is a finite linear combination of `cry(P,i)` since the appropriate U-column belongs to ran P or ran(1−P). Expanding the actual marked rho in this basis and applying `proxyZ` term-by-term gives an exact finite reconstructed coarse wave relative to q, with no altered gauge measure and no arbitrary extra phase beyond the actual p/word orientation. But its degree may reach the full one-particle dimension d; the ℓ1 of its coefficients in the normalized excitation basis is bounded only by 2^(d/2)||rho||. Expanding transformed U-column rows into coordinate cry words may add at most d^(degree/2), because each unit row has ℓ1<=sqrt(d). These dimension-dependent bounds are deliberately not presented as local fixed-order control. The actual small-field relative-vacuum expansion and large-field/rare-sector support must be established before k! max(1,A,sqrt(D))^k on a fixed marker degree can be applied to the actual transported interacting density. Exact finite marked beam preservation from the previous packet remains correct regardless of this gap.
