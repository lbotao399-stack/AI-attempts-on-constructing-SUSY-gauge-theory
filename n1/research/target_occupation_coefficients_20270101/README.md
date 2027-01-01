# Positive occupation coefficients for the original centered mass

At a fixed regular gauge field, the centered mass polynomial is the generating function of **nonnegative** cofactor weights of distinct occupied spin pairs. Their sum is exactly one. Group these weights by cardinality, multiply by the original Wilson density and divide by the single original vacuum. [`all_orders`](TargetOccupationCoefficients/Orders.lean) then gives the actual integrated coefficient of every order, including at configurations with a singular massless overlap operator.

Two useful consequences follow.

* [`admission`](TargetOccupationCoefficients/Saturation.lean) gives a sharp integral bound. At radius $t\ge0$, a scalar upper bound on the centered partition ratio at $t$ controls every measurable family of complex multipliers bounded by $t^{|A|}$ on the respective occupation lists. The same upper bound is necessary. A deterministic choice attains it.
* [`from_array`](TargetOccupationCoefficients/Final.lean) compares two radii $0\le t\le R$ with $R>0$. Subtract one and the [local distinct susceptibility](../target_distinct_pair_contacts_20270101/README.md) times $t^2$ from the absolute partition ratio and call the difference $E(t)$. On the same bounded bare array and recovering rows of cost $S$, eventually
  \[
   0\le E(t)\le CSt/2+CS^2t^2/8+(t/R)^3 E(R).
  \]
  With the [original index and support guard](../target_centered_susceptibility_20270101/README.md) the linear term drops out and the exponent becomes four. The guard is specific to the physical cutoff. It is not inferred from `IsCutoff` alone.

The mass variable generates coefficients at the original point. No change of the target sequence or physical vacuum is made. The estimates leave the local susceptibility, the recovering row and a useful bound at the larger radius as physical questions. In particular this is not a construction of `OneInputs`.

* [Proof, quantifiers and normalization](PROOF.md)
* [Joint import and axiom queries](CheckOccupationCoefficients.lean)
* [Verification and reproduction](RECEIPT.md)

Construction research for #1639 and #305 by Guo Shaoyang (@guoshaoyang-pku), with OpenAI GPT-6.3 Astra. No score or target change.
