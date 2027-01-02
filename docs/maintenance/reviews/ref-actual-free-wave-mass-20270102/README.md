# Exact fixed-special free wave graph and same-type mass response on the literal MID slots

Main 45ce40323324dbb3897467e97e394b13cbe824d3. Original Rectangular(3)–(7), ScheduleBands(2), GramPair §3, actual all-AP wave stencil and previous exact free first compression. This gives the exact free trial-wave dependence of the principal same-type mass slope and complete free graph, including the lifted p=0. Curved actual first selected mixed-source bounds remain separate; no T05 score.

## 1. Exact whole free graph for trial wave

Keep the original fine occupied graph X(q_r) and unaltered coarse reference H, whose graph is X_H=S0 X S0* by the actual box alias relation. The original actual trial column is S_z=e^(z/2) S0. The centered exterior substitution is a graph-map on the flat source and the actual output graph over the fixed plus-spin space is therefore X_out=e^z X_H. This is just the original ScheduleBands graph equation with the two actual scalar-multiplied columns. At lifted p=0 the physical occupied output is minus, as proved by the direct actual A_F/A_G compression block, and the same assertion in projection coordinates is the removable limit; do not evaluate the singular graph X_H(0).

Let P_+ and P_- be the fixed chiral spin projectors. The subspace given by X_out is exactly e^{z P_-} ran H. Its graph displacement relative to the original H is
```
 Y_z=(1-H) e^{zP_-} H [H e^{zP_-} H|_{ran H}]^{-1} H.
```
The inverse is only on the two-spin occupied coarse subspace (times color), not the original physical overlap inverse. In normalized graph coordinates of H, d_H=1/(1+|v_H|²) and H P_- H has scalar eigenvalue 1-d_H. Therefore the **exact complete free displacement** is
```
 Y_z = (e^z-1)/(d_H+e^z(1-d_H)) * (1-H)P_-H.
```
At lifted p=0 d_H=0, H=P_-, the expression is zero; v_H is never divided by there. This agrees exactly with original Rectangular(5) Y=-T A_G H. The accompanying scalar is the original compression lambda_z, whose formula was given previously; no extra overall wave normalization.

Since (1-H)P_-H=-(1-H)P_+H, differentiating at z=0 gives D_free=-(1-H)P_+H, the actual original opposite-type wave stencil. At p=0 its momentum derivative is -P_+ partial_p H(0), with the true original derivative partial_p_mu H(0)=i Gamma gamma_mu/2 for the smooth graph. The original all-AP diagonal wave test uses this actual direction, not a single-axis physical zero momentum. This fixes the free sign of the wave reading in the original convention.

For |z|<=1/4 complex and all real p, put F(z,d)=(e^z-1)/(d+(1-d)e^z), d in [0,1]. Its denominator modulus is >=2-e^(1/4)>0. Direct Taylor remainder |e^z-1-z|<=e^(1/4)|z|²/2 gives |F-z|<=4|z|². Also F'(z,d)=e^z/(d+(1-d)e^z)^2, so F'-1=O(|z|) uniformly on a smaller disk. Hence the entire actual free graph has a uniform quadratic wave remainder in operator norm, with its exact linear stencil sign. Full cover/derivative bounds require the original analytic cell strip (or the same uniform formula there on a reduced strip); no nonflat source estimate is inferred merely from real p.

## 2. Actual same-type principal mass at nonzero trial wave

At lifted p=0 the only nonzero actual alias scalar is t0=L0^-1/2, and with wave t_z=e^(z/2)t0. Fine principal P0=minus and coarse H0=minus. In original A_F/A_G compression, the principal occupied fine minus maps to coarse minus by t_z and coarse ker H (plus) to fine principal plus by t_z. On these coordinate blocks the actual inverse therefore has factor t_z^-1, all other alias contributions zero. This gives directly for the two same-type open ends of Rectangular(6),(7):
- the unpaired particle creation E_p*=T A_F on principal plus has factor t_z^-1 into coarse plus;
- the unpaired hole removal E_h* with E_h=B K A_G H, B=I at flat, has factor t_z^-1 on principal fine minus into coarse minus.

Changing one principal Fourier alias vector to the actual MID child coordinates contributes the original cell factor L0^-2. Thus each of the two same-type open physical ends, at a true MID child, is exactly L0^-3/2 e^(-z/2) on its corresponding zero band (in the actual sign convention and order). There is no internal contraction of a same-type pair, no raw lambda contact in native centered B, and no hard2 spin child multiplicity. Both same-type mass channels have the same scalar by the original paired spin/color symmetry. Multiplying both open ends, summing the true L0^4 MID child placements and restoring the actual h_in^-2 and outgoing h_out² coefficient units gives the exact principal lifted free response
```
 M_pr(z,v) = L0 (h_out/h_in)^2 e^(-z) v.
```
In particular the previous principal slope L0 (h_out/h_in)^2 applies at z=0. It is not constant in the trial wave; its exact derivative in z is -M_pr, and its correction from the zero-wave slope is O(|z||v|) on the actual small wave disk. In the reduced top fit use the same h_in=h_out bookkeeping as before, or keep their true displayed ratio. One may invert the leading term at the actual trial wave directly: v=e^z [v_out-(actual residual)]/[L0(h_out/h_in)^2]; or retain the original fixed zero-wave lambda_* and absorb this explicit small residual. Both are exact algebraic splittings at the same actual wave, neither inserts a physical mass.

This is the exact FREE principal source of the original wave/mass diagonal and cross derivative. The full first actual charged mass also has thermal defect bias, physical nonflat curved-row, guarded Gaussian, correction/reset and nonprincipal rooted contributions; their true absolute marked/coupled bounds are still needed. In particular no derivative of a hard Borel predicate or charge2 mass response at all physical arrays follows from this flat matrix identity alone.
