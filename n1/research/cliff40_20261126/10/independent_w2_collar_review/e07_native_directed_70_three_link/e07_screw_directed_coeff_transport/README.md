# Directed native three-link coefficient transport (local only)

Run from this directory with:
```
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 /Users/guoshaoyang/miniconda3/bin/python -B -W error check.py ../e07_screw_lowN_true_shared_face/native.py ../legacy c129963c5b9c737ee5c83c7c5b28647f9a0438cc83bd84d65c5e4337e36f09cd
```
Same original beta=8, odd-screw/AP, m=-1/5184 and two central defects as the hash-pinned native fixture. No altered measure or normalized thermal sign claim.

Exact lower-set nodes (x_i,y_j,u_k) use the index set i+k<=5, j+k<=4. All belong to the physical SU2 pair orbit domain. Newton coefficients follow by forward triangular substitution: any monomial's Newton basis product later in the lower-set order contains a factor zero at the current node. The expanded inverse is verified exactly in all 4900 entries. The enclosed N12 measure functional uses normalized S3 scalar Haar moments Catalan/4^j, positive Taylor and Bessel tails with directed fixed-point rounding, and exact E(v^(2l))=1/(2l+1) after factoring u=sqrt((1-x²)(1-y²))*v. This avoids either assuming positive N12 kernel or validating floating Gaussian sum. Physical tail comes from the preceding packet: <.03 times weighted monomial L1 with weight 3^k. No floating coefficient fit participates.

IMPORTANT: default output uses *hypothetical* actual native marked-node enclosures, centered on pinned native binary64 post-r returns. It is not a strict sign claim. Optional fourth argument is independently vouched rational interval JSON with format native-marked-node-interval-v1, reference_source_sha256, points (lists of strings), intervals (70 exact pairs). This code verifies and transports the claim but cannot validate independently that supplied bare intervals were computed outward; retain source/receipt provenance.

Smallest missing node step: form directed Fourier G0 using the physical 72nd cyclotomic roots at N6 odd screw, not a floating inverse residual. PIN gamma and source clover incl the two center defects. For each pre-r node, approximate M=I+Delta*K 36x36 and Y~M^-1; certify E=I-YM in a submultiplicative norm by outward propagation. Det(M) relative to exact determinant of Y is bracketed by (1±||E||)^36 when centered at identity. Use Pf positivity of the entire three-link fibre to choose its square root; do not take a branch from det phase alone. Separately enclose M^-1 RHS using ||error||<=||Y b-x||+||E|| ||x|| all over 1-||E||. Weight and sum pointwise marked intervals under the actual r tilt, via its outward 36-node rule or direct polynomial moments; no floating weights suffice for a rigorous radius. Required radius is printed; it is for post-r marks with original same reference and not the unsmeared inverse or raw gauge functional.

Even a strict positive conditional fibre result would only be fixed exterior; the original weighted outer integral with both positive and negative regions remains open.
