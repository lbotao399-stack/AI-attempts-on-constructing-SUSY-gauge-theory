# Flat toron dependence of the literal auxiliary heat scalar

Issue [305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), Step 05 / U05. Human operator Li Botao; OpenAI Dot, 2 January 2027. Input article head `886cfeabfa1d5407e5c06ebb1895c4e19ae4b608`, scientific main `45ce40323324dbb3897467e97e394b13cbe824d3`. This is an exact finite-regulator scalar obstruction and a uniform winding-tail estimate in the flat commuting sector, not the full normalized Gram comparison. No physical mass gap is used; no score change is requested.

## Literal regulator and obstruction

Use [Paper.Step02](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/886cfeabfa1d5407e5c06ebb1895c4e19ae4b608/formal/overlay/Paper/Step02.lean), [Paper.Target](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/886cfeabfa1d5407e5c06ebb1895c4e19ae4b608/formal/overlay/Paper/Target.lean), and [the actual auxiliary weight](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/45ce40323324dbb3897467e97e394b13cbe824d3/n1/research/target_reconstruction_20261230/TargetReconstruction/Statements/Auxiliary.lean). Here N counts **mid lattice sites in each direction**, not blocking depth. On the fine 2N lattice put constant commuting SU(2) links in direction 0, diag(exp(i phi/(4N)),exp(-i phi/(4N))), and identity links in the other directions. The two-link fermion transport has adjoint eigenvalues 1, exp(±i phi/N). All fine and mid plaquettes are the identity; the Wilson weight is exactly independent of phi at every beta and permitted cutoff. In particular these configurations are regular even at phi=pi.

After moving the four AP seams to the last links by a unitary diagonal sign change and using the AP Fourier basis, the four spin components of the squared Hermitian Wilson operator have the same symbol for each color and momentum,

    h(p)^2 = sum_i sin(p_i)^2 + (sum_i (1-cos(p_i))-1)^2
           = 1 + 2 sum_{i<j}(1-cos(p_i))(1-cos(p_j)),

with p_i=(2k_i+1)pi/N and with the direction-0 shift ±phi/N in the charged colors. The first equality follows from the Clifford anticommutator in the definition of Wilson mass -1; the second follows by expanding the square and using sin² p=2(1-cos p)-(1-cos p)^2. Thus 1≤h²≤49, uniformly for all these holonomies; this is a Wilson-kernel gap, not an interacting physical spectral gap.

For N=2 and phi=0, all sixteen momenta in each color have h²=13. For phi=pi the neutral color is unchanged, while each charged color has eight h²=7 and eight h²=19. Write f_u(r)=log cosh(u sqrt(r)/2) (r>0). With the spin multiplicity four and the Majorana factor one half, the exact log of the auxiliary gauge scalar changes by

    log auxWeight(u,pi) - log auxWeight(u,0)
      = 32 [f_u(7)+f_u(19)-2 f_u(13)] < 0        (u>0).                (1)

Indeed f'_u(r)=a tanh(a sqrt(r))/(2 sqrt(r)), a=u/2; the derivative of tanh(z)/z is negative for z>0 since
    tanh(z)-z sech²(z)= integral_0^z 2t sech²(t)tanh(t) dt > 0.
So f_u is strictly concave, and 13=(7+19)/2. This proves an actual finite-lattice incompatibility: a change of beta, even depending on u, together with any gauge-independent scalar, cannot cancel the auxiliary scalar pointwise on the whole flat toron family. It does **not** disprove the normalized word comparison: its other parameters, auxiliary marks and ordered continuum limit remain free. Nor does it compare full Pfaffians; (1) concerns the scalar prefactor alone. An exact finite-law matching argument that silently replaces this factor by a Wilson shift would be incorrect.

## Uniform winding-tail repair for the scalar in this sector

The obstruction is exponentially small at large N for subexponential heat time, uniformly in the flat holonomy. Set S_phi=1-H_phi²/49. The actual symbol bound gives ||S_phi||≤48/49=q. The operator is of range two on the mid lattice, with literal AP signs. For an integer k satisfying 2k<N, every closed path contributing to Tr S_phi^k has zero winding on the torus. Flatness makes its color transporter the identity and its AP factor +1. Spin/path coefficients are unchanged. Hence

    Tr S_phi^k = Tr S_0^k     for 2k<N.                              (2)

The statement uses signed matrix products before summing; no absolute expansion over all paths is assumed.

For u≥1 define the analytic scalar on |z|<1,

    F_u(z)=log cosh((7u/2) sqrt(1-z)),

using the principal square root and the analytic log specified by
    w - log 2 + log(1+exp(-2w)), w=(7u/2)sqrt(1-z),
where the final log uses its convergent power series. On |z|≤r=97/98, Re sqrt(1-z)≥sqrt(1-r); hence Re w≥u/(2 sqrt(2)) and |w|<5u. The logarithmic series is bounded in modulus by -log(1-exp(-1/sqrt(2)))<2 (use exp(1/2)>3/2 and log 3<2). With log 2<1, this yields |F_u(z)|≤8u. Cauchy's coefficient bound gives |[z^k] F_u|≤8u r^-k. The analytic series for F_u(S_phi) therefore converges in operator norm. On the actual real spectrum its continuous functional calculus is exactly log cosh(u H_phi/2).

The dimension is D=12N^4. For all k, |Tr(S_phi^k-S_0^k)|≤2D q^k, by the operator-norm trace bound. Combining that inequality with (2), the Majorana factor 1/2, and the exact geometric series gives

    |log auxWeight(u,phi)-log auxWeight(u,0)|
       ≤ 9312 u N^4 (96/97)^ceil(N/2),   u≥1.                         (3)

Here the ratio q/r=96/97 and 9312=8·12·97. Equivalently the ratio of positive scalar factors is between exp(-R) and exp(R) with R the right-hand side of (3). In particular it tends uniformly to 1 when log(u_N)=o(N) as N→∞ (including the slowly growing heat schedule of the cited construction). This result also holds if several axes carry commuting constant holonomies; the same zero-winding argument applies. It requires neither an assumption of weak gauge links in a global frame nor a physical energy gap.

## Scope and next gate

This isolates the nonlocal flat-holonomy part of the auxiliary scalar without treating it as an exact plaquette function. It is consistent with the finite-radius shell method in `native_referee_source_packet111_20261230`; the specialization to the literal flat toron gives a strict small-volume obstruction and an explicit all-holonomy quantitative bound. It does not supply a normalized comparison for rough fields, marked words, the same fitted full interacting history, the selected vacuum denominator, or the comparison of the remaining Pfaffian coefficients. Those are necessary for Step 05 / U05. No change to either rubric.

`verify.py` independently checks the exact N=2 squared-symbol counts using integer arithmetic and performs numerical sanity checks of the derived bound for several larger N and holonomies. The proof of (1)–(3) is analytic; these diagnostic checks are not a Lean certificate or a simulation of the interacting path integral.
