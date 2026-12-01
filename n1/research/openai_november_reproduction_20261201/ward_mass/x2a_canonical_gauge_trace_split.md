# X2a physical local supplier: the gauge-dependent canonical scalar contact

Use the original \(SU(2)\) adjoint Majorana canonical transfer at one unmarked slice, the physical Wilson \(\beta_N\), \(N\ge36\), mass cap, and the original signed hatted source normalization. This isolates one actual term of the Ward Schur cumulant; it is not a sign claim for that complete cumulant. It uses the signed transfer at pin [47d2c5d](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/47d2c5de6e57f84328261c47aefac4ae17a6a7fb) and the exact unmarked scalar differentiation in thermal_scalar_four_deletion.md.

## 1. Complete hole mass insertion

Let \(a=4+m\), \(b=aI-\tfrac12\sum_{i=1}^3(T_i+T_i^\dagger)\) on the \(6N^3\) original one-particle canonical spin–adjoint indices. The spatial Wilson shifts here act trivially on the two canonical spin entries, and are exact unitary based links with the original spatial boundary conditions. The spectrum of \(b\) is in \([a-3,a+3]\subset[\alpha,7+1/2592]\), \(\alpha=2591/2592\). For a whole unmarked slice mass variation the normalized hole generator before the common canonical and kinetic conjugations is
\[
 H_0=d\Gamma_{\mathrm{hole}}(b^{-1})
 =\mathrm{Tr}_{1p}(b^{-1})(U)I-d\Gamma_{\mathrm{occ}}(b^{-1})
\]
in the diagonal instantaneous Fock convention (or its fixed transpose convention on occupation indices, with the corresponding polar). This is exact on every occupation sector. The \(\mathrm{Tr}_{1p}\) part is a multiplication operator on gauge configurations; only its flat-field value, independent of links and time, is a true scalar. The common polar conjugations of the full Fock \(e^R M_b e^{R^\dagger}\) and the physical kinetic-centered transfer preserve this split and pointwise order before conjugation. The original integrated Ward projection nevertheless involves mixed marked rows, so an operator sign does not fix its signed covariance.

## 2. A link-local bound on the *actual* scalar trace

Write \(\rho=3/a<1\), let \(s_p=1-\tfrac12\operatorname{tr}_{\rm fund}U_p\), and \(S_s=\sum_{\text{spatial }p}s_p\) on this slice. The convergent geometric series on the actual finite torus yields exactly
\[
 H_{\rm tr}^{\rm flat}-H_{\rm tr}(U)
 =\frac2a\sum_{\ell\ge0}\rho^\ell\sum_x
       E\left[(3-\operatorname{Tr}_{\operatorname{Ad}} U_\gamma)
                   1_{\{\gamma\;{\rm closed\ on\ torus}\}}\right], \tag{1}
\]
where \(\gamma\) is the length-\(\ell\) uniform simple spatial walk with six actual oriented choices per hop starting at \(x\). The factor two is the unchanged canonical spin multiplicity, and \(H_{\rm tr}^{\rm flat}\) uses identity links on the same spatial torus. Every summand is nonnegative, including winding loops, so the exact sign is pointwise.

For \(\ell<N\), a torus-closed lifted path is contractible. Sort its signed coordinate steps by adjoining orthogonal interchanges, canceling adjacent reverse steps along each axis. It is a product of at most \(r_\ell=\ell(\ell-1)/2\) based conjugated oriented unit plaquettes at deterministic offsets depending only on its shape. Conjugation preserves the Hilbert–Schmidt norm. For adjoint orthogonal matrices \(V_j\),
\[
 \|I-\prod_{j=1}^r V_j\|_{\rm HS}^2
    \le r\sum_{j=1}^r\|I-V_j\|_{\rm HS}^2,
 \qquad
 3-\operatorname{Tr}_{\operatorname{Ad}}U_p
       =8s_p-4s_p^2\le8s_p .
\]
The first inequality is telescoping plus finite Cauchy–Schwarz. Sum over translations \(x\): the sum of defects for any particular face occurrence in a fixed path shape is at most the full \(S_s\), including wraps. Hence the summed trace defect of that shape is bounded by \(8r_\ell^2S_s\). All loops of lengths below four are backtracking at these cutoffs and vanish from the difference. Winding at \(\ell\ge N\) needs no flattening: every \(SU(2)\) adjoint trace is in \([-1,3]\), so its defect is at most four. Consequently, without requiring small curvature,
\[
 0\le H_{\rm tr}^{\rm flat}-H_{\rm tr}(U)
 \le \frac8{a^5} S_s
       + \frac{16}{a}\sum_{\ell=5}^{N-1}\rho^\ell r_\ell^2 S_s
       + \frac{8N^3}{a(1-\rho)}\,\rho^N. \tag{2}
\]
Here the length-four contribution was computed exactly: there are precisely eight oriented rooted traversals of each unit plaquette, their coefficient including spin is \((2/a)\cdot 8/(2a)^4=a^{-5}\). Every other length-four closed path is a retrace, hence the full length-four term in (1) is
\[
 a^{-5}\!\sum_p (3-\operatorname{Tr}_{\operatorname{Ad}} U_p)
      =8a^{-5} S_s-4a^{-5}\sum_p s_p^2.
\]
The constant \((16/a)\sum_{\ell\ge5}\rho^\ell r_\ell^2\) is finite, cap-uniform and independent of \(N\); the long sector in (2) intentionally includes all paths \(\ell\ge N\), not only genuinely winding ones.

## 3. Use at the same-historical scalar Schur response

In the kinetic-centered transfer the normalized relative insertion for differentiating the **spatial** part of the Wilson \(\beta\) weight is \(-S_s\) acted on by the same polar, since the spatial scalar density commutes with the site's full Fock multiplier. Thus in the constrained direction \(\partial_m-\xi\partial_\beta\), the exact length-four gauge part of the scalar hole-trace insertion is, after the legitimate field-independent subtraction,
\[
  (\xi-8/a^5) S_s+4a^{-5}\sum_p s_p^2
\]
with the remaining ordered terms of (2), the full occupancy part, and the temporal kinetic \(\beta\) variation also retained. In a fixed-\(\beta_N\) analysis \(\xi=0\). In a stiffness-constrained analysis \(\xi\) is determined by the physical monitor, not chosen to cancel this expression; the actual temporal and source-dressing parts cannot be omitted. The expression only shows the **shared local operator** in the two derivative directions. It is not an asymptotic cancellation estimate.

For the whole mass derivative (all source positions included) adding a *common* true scalar to every row direction cannot affect the physical projection because the frozen residual has zero hatted integrated expectation. If some slots are masked differently between \(c,d,\tau\), their unmatched terms must be retained separately; the argument does not drop them. The actual remaining bound is the signed wedge cumulant (4) in x2a_connected_ward_schur.md, of size at most \(W/5\) for \(0.8\) slope. Equation (2) controls the gauge-sensitive trace term against the **genuine spatial action mark**, but gives no volume-uniform bound after dividing by \(W\); the actual projected mixed current–action covariances, occupation response and overlapping mark contacts remain. All exact finite checker fields are actual choices of adjoint links with winding and original plaquettes; the check is not the full physical Haar trace and claims no X2a increment.
