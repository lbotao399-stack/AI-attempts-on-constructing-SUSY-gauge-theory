# Positive Haar-volume original Ward bracket around the mixed N36 field
Center: #160 b8a7149566fab1068bc71aeb92610c329c9df02f, n1/research/cliff40_20261126/10/independent_w2_collar_review/physical_gates_2300/b08_mixed/{RESULT.md,receipt.json}. GitHub blob was read-only fetched and receipt verified byte-identical. Keep the physical unblocked Wilson D_W, full χ probe, original t=12 spatially summed mark and centered difference, thermal AP and original compact Wilson action. Use |m|≤1/20155392 for the bare diagnostic bracket only; β=β_W is independent of m and U. No integrated physical terminal β0/H4 or negative-only reflected-chart closure is asserted.

## Explicit geometry, charge sign, and source control
Let A be the product of all open unit-quaternion Euclidean chord balls of radius δ=2^-80 around the exact center; B_links=4N^4=6718464. For each fundamental link, ||Ad(U)−Ad(U*)||≤4δ by conjugation and its inverse via telescoping (constant 2 is possible with the quaternion conventions, not required). The same AP sign multiplies both translations. Each Wilson direction's forward/backward shifts act on orthogonal gamma-projector eigenspaces, hence ||D−D0||≤16δ in the complete spin-color Hilbert space, not just neutral p=0. Center has Re D0≥1/648+m>1/650 from AP unit time links; on A, Re D≥1/700 at all masses, and ||G−G0||≤16 δ·650·700, ||G²−G0²||≤(650+700)||G−G0||. Majorana charge-normalized Pf is real on this compact Wilson family. Continue the bare mass to a large positive value at each U; the positive Hermitian-part lower bound cannot close along that path and the leading mass Pf orientation is + with the same Pf(C). Hence Pf(CD)/Pf(C)>0, and det/singular values give the uniform lower bound 700^(-6N^4). No orientation assertion is needed outside A.

Each original four-leaf curvature color vector has norm ≤2 and drift ≤8δ: an exact leaf is a product of four unit quaternions so its imaginary part changes by ≤4δ; in generator T_i=−iσ_i/2 convention a clover color vector is half the sum of four leaf imaginary parts. Use ≤6 planes and norm-one spin factors; point source/sink row/operator norm ≤12, drift ≤48δ for χ,T,S alike. The actual local block of the fermion Green function has norm at most the full Green norm. Applying source and sink differences separately to each of the N³ spatial summands, trace ≤4 times operator norm, and combining the two centered derivatives with absolute weights 1/2+1/2 gives all six conservative bounds:
```
eps = 4 N³ [ 1152 δ·700 + 144·(16 δ·650·700) ] < 1.620e-10,
eps' = 4 N³ [ 1152 δ·700² + 144·1350·(16 δ·650·700) ] < 2.186e-7.
```
These estimates use the original local full rows, not an assumption that perturbations preserve the magnetic Abelian ansatz. Hopping-normalization m factors common to U cancel from normalized means; the proof uses charge-normalized measure as in native check.

## D-safe aperture with strict margins on A, also after local integration
Center |marks|≤7 and |mass derivative|≤2000 on the full bracket from closed y0,y1 expressions: a=1+m, a^j in (999/1000,1001/1000) for 0≤j≤36; |y0|≤.001, y1≤.501, and quotient differentiation bounds |y0'|,|y1'|<100. Exact center D≤−16 E²(M²−E²)(49/100)^2<−8 and P endpoints beyond ±5e−7. With e=eps, the product-determinant drift is bounded by 28e+2e², leaving D<−8 and strict endpoint margins p=4.9e−7 on A. Center derivative P0'<−8 by differentiating the pinned factored P0 (check.py); using bound 4(7 eps'+2000 eps+eps eps') leaves P'<−7. Thus each U in A has a unique simple P zero in this mass bracket and nonzero D throughout. The assertions are not that P keeps a uniform sign between the endpoints or that each root remains m=0.

For positive fixed β weight w(U,m)=exp(−β S_g)Pf(CD)/Pf(C) on A, all six local normalized first moments inherit eps. The derivative of a normalized local moment is E_A[mark']+Cov_A(mark,∂m log w). Relative to center, |(log w)'−(log w0)'|≤6N^4||G−G0|| since ∂m log Pf=Tr G/2; using the local mark range gives covariance ≤4eps·6N^4||G−G0||. Thus the same P', D, strict P endpoint claims hold for the determinant formed **after** normalizing the restricted joint original Haar integrals on A. This derivative is for fixed bare β; a moving physical chart has additional β derivatives and is not certified.

## Haar and complement burden
An S³ Haar angular radial density is (2/π)sin²θ. The chord cap contains θ≤δ; sin θ≥θ/2 there gives single-bond probability >δ³/24>2^-245. Therefore |A|_Haar>2^-1646023680. Original action S_g drifts by at most 24N^4δ. A fully explicit positive lower bound at fixed β≥0 is
```
Z_A > 2^-1646023680 · 700^-10077696 · exp[−β(8771328/5+24N^4 δ)].
```
This is an absolute restricted charge-normalized weight, NOT the normalized probability of that patch, nor a statement that it is appreciable.

At either endpoint write a=(a_s1,a_s2,a_tau1,a_tau2) for the raw integrals over A, b for the raw integrals over A^c with actual signed Pf weight. Let e=||b||∞ and v=e/Z_A. All four |a_i|≤K Z_A with K=13/10 (explicit in checker); |P(a)|≥p Z_A². The algebraic difference |P(a+b)−P(a)|≤4K Z_A e+2e². To erase or reverse the endpoint sign, necessarily
```
v ≥ sqrt(K²+p/2)−K > 9·10^-8.
```
If one controls only absolute integrals of original |w·mark| on A^c, their maximum upper bounds e and so must meet the same minimum to possibly erase sign. For global P the actual criterion is an upper bound below the threshold at BOTH endpoints (with competing signed contributions summed first), plus control of global D and nonzero Z on the same chart. A separate D sufficiency check is 28 v_D+2v_D²<8 for v_D=||b_(c,tau)||∞/Z_A; no such error budget, stationary claim, or global sign is supplied. Outside Pf may have either sign. No averaging of per-field determinants, no replacement of the ensemble by A, and no assertion that geometry pays an interacting B08/H4 gate.
