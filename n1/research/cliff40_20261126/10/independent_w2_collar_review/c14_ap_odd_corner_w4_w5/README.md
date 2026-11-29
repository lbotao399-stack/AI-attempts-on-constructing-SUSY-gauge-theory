# C14/W5: the flat AP odd corner differs from W4 at second order

Pins: [W4 reference, equations 1a and 4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7149adc7a1d6f8c3618a2a1350f8f26f76af1090/n1/research/cliff40_20261126/05/covariant_dirac_reference.md), blob c045b3de441d0ef35dae4a8c07339cdd7f517cb5; [W5 bare Wilson, equations 7, 10, 13, 17](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a901387556ac578738baa8c5e0c5360bcc865656/n1/research/october_route_20261125/w5_soul_step/conditional_measure/odd_ratio_and_complex_tube.md), blob a85e733a157e928fbc1ba0a3dead1c15006f67ed.

Take flat links, ratio three, odd coarse antiperiodic temporal side, and the self-inverse momentum (π,0,0,0). In W4 the Clifford part vanishes pairwise on the aliases for all real μ. The inverse is
`1/2 + (1−2 tanh(μ/2)/μ)/(z μ)`,
with the continuous value at μ=0. Indeed the AP Green function on the unit circle gives Σ_{q=(2n+1)π} 1/(q²+μ²)=tanh(μ/2)/(2μ) by geometric images; insert the alias weight 4/q² and use partial fractions. The deviation from 1/2 is odd, with expansion μ/(12z)−μ³/(120z). Expanding the alias resolvent leaves an absolute remainder bounded by r^5/[120 z(π²−r²)] for |μ|≤r<π; at r=2^-16 and z≥1/2 this is <2^-89.

For the actual W5 bare Wilson step in the same corner, the 3-cell forward temporal shift T has entries T01=T12=1,T20=−1, so T³=−I. The spin branches use D=(1+m)I−T and its transpose. With u=(1,1,1), the Schur scalar is 3[1−uᵀ(D+uuᵀ/3)^−1u/3]. Equivalently the three fine aliases π/3, π, −π/3 have weights 4/9, 1/9, 4/9 after the normalized block, giving the independent inverse
`S^-1=1/3+(8/27)(m+1/2)/(m²+m+1)+(1/27)/(m+2)`.
At |m|≤1/108 every unshifted fine alias has modulus at least one, which bounds the inverse deviation from 1/2 by |m|/[3(1−|m|)]≤1/321. In particular S>1.987 on this real window.

The W5 Taylor expansion is 1/2+(5/36)m−(7/24)m²+O(m³), rather than W4's 1/2+μ/(12z)+O(μ³). Even calibrating z=3/5 makes only the linear coefficient agree if m=μ; the quadratic discrepancy cannot be removed by a fixed kinetic rescale. A separately verified nonlinear mass map might match this one mode; no same-law interacting estimate or global G2 floor follows.

The standard-library checker independently solves the lifted 3×3 problem over exact rationals and compares the alias formula for 217 masses and both spin branches. It also derives the W4 Taylor coefficients and checks the stated conservative remainder using π²>9.
