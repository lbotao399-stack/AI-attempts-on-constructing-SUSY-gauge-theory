# Directed original midpoint raw low-channel sign

Same original AP N6 U700050 (exact normalization of each raw dyadic quaternion), m=-1/5184, source 0 magnetic B, midpoint sink t3. Bound original raw spatial sums D4×B and BB in the surviving C gamma0 projection. Source and site stencil footprint and reflection parity are specified in midpoint_low_channel. No fitted coefficient, new solve, Monte Carlo, or Git.

The checker validates untouched #53 runtime files, the U NPY, the three-source cache from #160 1d0f4aef and the prior midpoint receipt. It does not trust that receipt’s floating entries to center uncertainties. Evaluate exact normalized dyadic link intervals with outward nextafter after each binary64 operation, and use four cyclic quaternion leaves divided by 2 for the original clover. For dot transport, build the rational normalized adjoint matrix with its exact sign convention; the t2/t3 forward bonds are away from the seam, while the stored propagator and the solver residual are native AP. Compute Clifford row products as exact Gaussian-integer coefficients which are then applied with explicit complex rectangular intervals (no ordinary floating BLAS sum used to bound the mark). Spatial sum uses directed component addition. IEEE correctly rounded binary64 basic operations and square-root/nextafter are assumed; the output intervals concern the exact normalized original model.

Let X be the frozen binary64 cache, X* the exact normalized-model solution. Independently certified prerequisites from #160 whole.json: ||D X−b||_F ≤ 2.999e−12 (rounded upward from center) and sigma_min(D) ≥ 5/7776. By observable_residual_cert, analytic dual row norm ≤2160 for BB and ≤17280 for D4×B; Y=0. Enlarge the already-directed evaluation of ℓ(X) by these solver-only widths. Divide only after verifying a strictly negative BB interval and positive D4 interval. The stable bounds are in receipt.json; propagation encloses a strictly negative quotient about [-.282537, -.270925]. Existing archived floating center values are not used to decide the signs.

These boxes apply to one same-field ordered thermal projected point pair, not the coherent-adjoint Gram, signed path-integral mean, a physical tuned trajectory, or a uniform E07 vanishing result. For the same bare χ source and B sink normalization, the D4-to-BB ratio picks up a positive 1/a (the common g^-2 cancels). The exact chosen orientation or independently positive scalar normalization preserves the sign; a sign-convention reversal, additional mixing, or changed composite source is outside this claim. The quotient is not a prescription for renormalized c.

Run with Python 3.10+/NumPy/SciPy, no actual factor solve:
    python -B -W error check.py --native-dir PATH/untouched_upstream_53_sources \
      --field PATH/start-700050.npy --anchors PATH/anchors.npz \
      --midpoint PATH/midpoint_low_channel/receipt.json

