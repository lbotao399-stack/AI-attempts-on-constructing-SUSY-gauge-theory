# Native correlated exterior integration for the 18-odd left cut

At k=1,s=0, still conditioning on the four genuine original separators (with unchanged p1/p2 independent radial product, all relative p2 angles and all common source directions), there are two new certified **integrated** domains under the original native left Gibbs factor:
- For any fixed values of the other fifty odds, simultaneously integrate six active exterior odds over their SU(2) chord caps of radius 1/25000. Actual non-product posterior gluing gives upper -.034409083026, including all extra derivative-and-weight covariance terms.
- Simultaneously integrate all fifty previously free-but-conditioned odds over their entire native Haar support and the six active odds over chord caps of radius 1/80000. Keeping the original correlated Gibbs weight, the mixed log derivative has upper -.081654131337. At 1/60000 it is still certified upper -.002923732743. This is all 74 left variables integrated but with a measurable six-coordinate restriction, **not** the unrestricted left integral, not a posterior dominance bound against its exterior complement, and not the full 168 or a four-pin integrated response.

## Exact Gibbs gluing

At a given exterior state v, disintegrate the whole native left partition as W(k;v) Z18(k,s;v), where W contains every original exterior-only factor. Exact native source verification: the five marked bonds are all inside the old cut and none incident on the fifty-six exterior odds. The common source-bearing fixed-p1 factor can always be taken out of the exterior integral, added back to the signed conditional responses, and ignored only in fluctuation terms as it is constant in v. No product approximation is made to the exterior posterior mu(dv) proportional to W(k;v) Z18(k,0;v) times the physical Haar (restricted only in specified supports). All supports and conditioned spins are k,s-independent; compact domains and analytic kernels justify differentiation.

For A=∂s log Z18, C=∂s² log Z18, D=∂k∂s log Z18, B=∂k log(W Z18), J=∂k∂s² log Z18, the exact relation is
    J_integrated = E_mu J + Cov_mu(C,B) + 2 Cov_mu(A,D) + Cov_mu((A-E_mu A)^2,B).
Thus averaging J alone would be invalid. We bound all cross terms for the actual correlated posterior without sampling it. Only the first term uses the old pointwise sign certificate.

## Concrete deviations

The six active collar spins have verified left incidences: 25 original unmarked integrated C1 even contacts (distinct even nodes) and 23 native ordinary bonds (none between two cap spins). Their six genuine internal-affecting C1 even factors have total integrated-odd degree 7; all other factors are source-free outside the 18-variable reference after relabeling the old constant terms. As in the collar, subtract the s-independent x=0 anchor in the internal log tilt Dv: |Dv|≤7r/4, |∂k Dv|≤36r, and put the entire scalar factor back into W. Let e=(7r/4)/(1-7r/4), L=e/(1-e), b=(upper 2/sqrt(3))*L+L². Relative to the center conditional law's common anchors A0,C0,D0:
    |A−A0|≤L;
    |C−C0|≤7L, since C=E U−(E A_mark)^2;
    |D−D0|≤5L+382b+36r, from exact D=E (A_mark)_k+Cov(A_mark,B_inner).
These bounds hold also when the other fifty odds vary, since they do not change the normalized source profiles. The internal contribution to |B−B0|≤382L+36r after subtracting its center’s scalar score. No derivative of an exterior weight is estimated from normalized conditional sign.

With the other fifty fixed arbitrarily, the outside-only score (including the restored six x=0 factors) changes from its center by ≤(3×25+23)r=98r: native even log thermal gradient norm ≤3 and primitive thermal gradient norm ≤1. If the fifty also vary, the native enumerator gives 196 even factors and 180 primitive bonds whose source-free score can vary, outside the six modified inner factors. The sharp simple centered cap of these terms is 4×196+180=964 using C1 scores in [0,8] and primitive scores in [-1,1]. Add 18r for the six x=0 subtraction factors, not 98r again. Other fixed factors shift B by a constant only.

For all these bounds choose fixed anchor constants at each legal separator/source direction. If deviations from respective constants are δ_A,δ_C,δ_D,δ_B, then every posterior under these bounds satisfies
    |gluing correction|≤δ_C δ_B + 2δ_A δ_D + 2 δ_A² δ_B,
because each variance is bounded by the squared deviation around any fixed center, and E(A−EA)^4≤4δ_A² Var(A)≤4δ_A^4. Thus no hidden sign assumption or covariance cancellation is made.

At six radius 1/25000 and fifty fixed, the correction is ≤.000020308204. At all fifty released and six radius 1/80000, correction ≤.147621710685; this is paid by the strict pointwise bound at the smaller cap. All fifty release with six radius 1/50000 remains **unresolved** under this conservative certificate, not a counterexample. These small caps have nonzero Haar and finite Gibbs mass; nothing here says their contribution dominates the unrestricted complement.

Replay (no previous numerical banks need rerunning):
    cd the native replay root
    python3 ifleft74-cycle5-glue/check.py
Proof produces exact rational directed bounds against the pinned actual incidence and previous sign certificate.
