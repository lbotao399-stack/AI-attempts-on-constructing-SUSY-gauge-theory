# A bounded direct-target native Ward estimator, with certified clipping bias

Use the same original unpinned N6 β8 bare |m|≤1/41472 law and the 18
literal original channels in ../b08_signed_native_ward_transfer/README.md.
For a single scalar channel O, cap it symmetrically at T=1412*10^7.
Keep weight/sign normalization separate. Do not replace polynomial
raw cofactors by zero in analytic proofs of the unmodified integral.

Outside the rare set λ_min(W)≤η+10^-7, the proven operator bound implies
|O|≤1412 ||D^-1||≤T, so clipping changes nothing there. On the bad
set, |O−clip_T(O)|≤|O|. At a fixed mass analyze this via the raw cofactor
bound |P_m O|<10^5062, even as P_m tends to zero. The product-Haar bad
event has measure <10^-14770, and Wilson e^-8S≤1. Thus unnormalized
clipping bias in either sign convention is <10^-9708. Z_abs>10^-9224 and
Z_signed>10^-9225 give absolute per-channel bias <10^-484 and <10^-483,
respectively. Under a direct |P_m| chain both clip_T(O) and
sgn(P_m)*clip_T(O) are uniformly bounded and have finite stationary
second moments. Clipping is directly on the computed mark, not on a
possibly incorrect gap surrogate; no extra eigenproblem is needed.
For transformed means, include certified arithmetic and Markov sampling
uncertainty separately; this is a deterministic tail bound, not
a claim that T gives a practical concentration bound or mixing rate.

At the specific mass m=0, direct |Pf_0| sampling also has finite
stationary second moment for the original untruncated channels. On
invertible fields, with singular pairs s_1=min,…,s_7776,
|P_0| |O|²≤1412² (prod_{j≥2} s_j)/s_1. The numerator product is bounded
uniformly by the same Frobenius/AM-GM argument as the cofactor bound,
and s_1≥λ_min W from accretivity. The prior sphere-net rare-event
bound scales as x^(5184−1296)=x^3888 for {λ_min W≤x} as x tends to zero:
fix a known norm floor at one larger cap, scale chord radius as √x,
and allow the real-count upper for the net. Layer-cake integration then
gives finite reference-Haar E[1/λ_min W], so the signed/absolute m=0
integral is finite by e^-8S≤1. This is for direct m=0 sampling only.
It does not resurrect a finite-variance assumption for importance
reweighting from the older m_b generator, or imply direct untruncated
negative-mass channels have finite variance.

Operational implication: run original |P_m| at each target m and use
the certified clipping if a bounded measurement is required. Never
infer a bracket from pointwise sign changes. No sampler run or GPU.
