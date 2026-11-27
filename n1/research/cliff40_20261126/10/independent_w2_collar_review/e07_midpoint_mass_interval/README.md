# Directed common bare-mass interval of literal same-field midpoint D4×B and BB

Original AP N6 field U700050, exact normalized dyadic raw links, magnetic point B(0) source, Cγ0 projection of the full midpoint t3 site D4 and BB spatial sums. Under original four-leaf clover and transport, these are fixed linear row functionals ℓ_D4,ℓ_BB on the point-source propagator at this field. Neither field nor row is varied, and no physical subtraction coefficient is fitted. Claim covers m∈[−1/2592,0], original same mass chart known by temporal holonomy to have Re D≥γ=5/7776 and Pf orientation strictly positive. No new solves.

Input is shared #160 NPZ anchor 1d0f4aef with previous U NPY. The portable per-anchor evaluator rebuilds the actual normalized-dyadic original AP residual with outward binary64 and evaluates original quaternions/clover/spin tensors with explicit directed arithmetic, not archived float centers. This yields all three anchor residual budgets/numerical mark boxes. Original physical operator identities and AP source support are the same as midpoint_outward_sign. Weighted row-norm caps 20.399 (BB) and 54.091 (D4×B) come from weighted_good_tube’s independent original clover coefficients and are tied by its hash. Basic IEEE correctly rounded binary64 elementary operations/sqrt/nextafter assumed for the directed code; propagated rational bounds use exact arithmetic.

## Resolvent derivative and certified enclosures
Set t=m+1/5184, h=1/5184. D(t)=D(0)+tI, B fixed, X(t)=D(t)^-1 B. An original resolvent derivative at a normalized fixed gauge field is X'(t)=−D(t)^-1 X(t). Let P(t) be the quadratic interpolant through frozen cached binary64 columns at t=−h,0,h and P₂ its quadratic coefficient. With true directed residuals R_i=D(t_i) X_i−B,
    E(t)=D(t)P(t)−B=Σ_i L_i(t)R_i+t(t²−h²)P₂.
The vector residual uniform bound is e0≤5r/4+(2/5)h³||P₂|| (strictly upward from exact cubic factor 2/(3√3)), and derivative e1≤4r/h+2h²||P₂||. This follows from explicit quadratic Lagrange basis norms on this interval. Then ||X−P||≤e0/γ, ||X'−P'||≤e1/γ+e0/γ² by differentiating the exact resolvent error identity. Propagate each using its actual fixed oriented row norm. The checker independently encloses original P₂ from all cached columns and the coefficients of scalar ℓ(P); intersects differentiated center enclosure with full quadratic+error enclosure. Ratios divide only after BB stays strictly negative. Same-field signed cofactor numerators have the same signs as raw marks since this whole field/mass chart has positive Pf; no lower bound on their signed ensemble averages.

Numerically BB is strictly increasing in the mass variable; D4 derivative interval still crosses zero, so do not claim it decreases despite decreasing frozen anchor readouts. Both actual exact marks stay separated from zero and the ratio remains between −.276954265 and −.276499197 throughout the full prior mass window. This is a proof of a fixed measured field, not fixed-output coupling or normalized Ward ensemble control.

## Why retuned x_g does not inherit it
Even at one configuration, if the gauge/source point is moved to x_g then derivative is dX=D^-1(dB−(dD)X) and dℓ carries an extra changing original clover/transport row; dD is not just dm I. Physical external normalization and coupling scale also move. In the true signed Ward ensemble, varying the gauge action/positive envelope and signed denominator adds measure-derivative terms, and Pf zeros require direct cofactors. None of the fixed-U derivative bounds controls those directions or the required common physical trajectory. No new solve, sampling, GPU or Git.

Run via Python 3.10+/NumPy/SciPy:
    python -B -W error replay.py --native-dir PATH/untouched_upstream_53_sources \
      --field PATH/start-700050.npy --anchors PATH/shared_anchors.npz \
      --midpoint PATH/midpoint_low_channel/receipt.json \
      --weighted-tube PATH/weighted_good_tube/receipt.json

Portable input locations on #160 are `../b08_archive_recovery/near_zero/pointwise/`
for the field and anchors and the previously checked original directed midpoint and
weighted-good-tube receipts. Use their declared hashes, not a different seed or gauge
price. Replayed complete receipt byte-for-byte with original #53 modules.
