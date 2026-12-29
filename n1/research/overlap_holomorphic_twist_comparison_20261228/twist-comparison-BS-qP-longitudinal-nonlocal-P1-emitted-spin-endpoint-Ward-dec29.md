# Nonlocal longitudinal P1 endpoint of ordinary qP: exact radial coefficients, with opposite background Ward term

This computes the genuine nonlocal emitted-spin endpoint in the ordinary first-positive P mixed self-response, under the longitudinal odd gauge parameter H from the linear current spectator. It goes beyond the previously computed purely local R endpoint coefficient. It is still a selected ordinary gauge-compensation calculation on punctured domains with a specified radial source/profile, not a fixed physical high current coefficient or a replacement for the actual proper receiver.

## 1. Complete local H profile and endpoint possibilities in the mixed P1 term

Let external selected spinor polynomial X_k(v) be homogeneous compatible Weyl and harmonic of degree k. For compact radial f define U=G0*(fX_k)=h_k(r)X_k(v) globally. Then the exact Maxwell longitudinal parameter is
 H(v)=-4s(γ·∂U)_1= -4s h'_k(r)/r (γ·v X_k)_1
      = +8s h'_k(r)/r p(v) X_k(v)
in the corresponding pure dotted spin direction, since γ·∂X=0 and (γ·v)_{1,+/-}=-2p_n/m. This agrees with the earlier interior H formula because h'_k(r)=-r/(2k+4) when f=1. The exterior is now retained, not replaced globally by the interior polynomial. Exact radial derivative:
 h'_k(r)=-r^(-2k-3) ∫_0^r t^(2k+3) f(t)dt .
This follows from ΔU=-fX and regularity at0; h_k has the decaying convolution boundary at infinity.

At zero external gauge background the canonical firstweak P source mixed response removes its curvature and one spin by the ordinary gauge-spin cubic, yielding a local P spectator and a soft spin emitted at loop variable v. This source response may be nonlocal as a function of external spin background before proper Taylor extraction. Its odd spin variation δ_X X=−(g/2)[H,X] must therefore be applied to that emitted X(v), with FULL H(v), not just to an assumed already local ℓ R coordinate. Variation of the unvaried P spectator at y=0 cannot supply the selected component: its intrinsic derivative order d_s≤1, while H from an external spin jet of degree k starts at degree k+1. Varying that spectator produces two selected outgoing spin jets with total degree at most d_s−1≤0; the minimum sum of degrees of any two of the three target jets is1. This excludes the spectator endpoint in this target without any coefficient assumption. The usual grade1 local scalar/gauge tadpole source terms with unchanged spin slots also cannot generate three total derivatives by this variation at a true rooted Taylor read; true receiver/profile changes are still separate. The emitted-spin endpoint of the mixed source is the present nonlocal calculation.

## 2. Exact signed angular coefficient of δ_X P1

Use the same seven P polynomial rows and twelve allocations, with F unchanged spectator color, a the color of H/external current spectator, b the other emitted spin. The original mixed spin response for hard spin color B, P curvature D, soft e brings ε_{e D B}, normalized raw factor −2g against product of two scalar G0 kernels. The spin endpoint δ_X X^e(v)=−(g/2) ε_{e a b} H^a(v) X^b(v). Substitute H expression above. P epsilon is ε_{B F D} for first hard slot and ε_{F B D} for second. Include (-1)^hit from the genuine odd spin variation of the emitted operand in the ordered two-spin P1 source, and external odd permutation to target order; remaining order is (a,b,F) or (F,a,b). The exact summed color coefficient (including these two signs) is +2 in all twelve allocations.

Both scalar derivative propagators join y=0 to v: P-curvature factor
 (m_ν∂_{y,n}−n_ν∂_{y,m})D_y^{curv} |v-y|^-2
and P-hard-spin factor (γ^ρ γ_ν)_{β i} ∂_{y,ρ}D_y^{spin}|v-y|^-2, with their actual separate derivatives, both stripped of 1/(4π²). Multiply the external polynomial p_a P_a P_b from H and other emitted spin and integrate the normalized S³ angular moment. The exact Fraction/SymPy checker outputs the twelve angular values and signs; after the signed P coefficients, color2 and spectator selection, total by harmonic degree k of H is
 k=0: +1/18,
 k=1: 0,
 k=2: −1/6.
No assumption about the desired zero qP coefficient entered this calculation. In particular the nonlocal spin endpoint is nonzero.

The common raw normalization is (−2g)(−g/2)(8s)/(16π⁴)=s g²/(2π⁴). Include sphere area2π² and full P/output/current conversion −1/(32s) to get −g²/(32π²). Engineering radius power of the remaining scalar integral is h'_k(r)/r²: two differentiated kernel factors have total power −6−(2−d_s), H times soft spin external polynomial degree4−d_s with h'/r, and radial volume r³. At a shared punctured UV radius ε below the inner f=1 ball,
 ∫_ε^∞ h'_k(r) dr/r²
 = − [1/(2k+4)] ∫_ε^∞ f(t)dt/t − 1/(2k+4)².
This is exact by exchanging the radial integrations: t≥ε gives the first term; t<ε, f=1 gives the finite second term. With I_f=∫_ε^∞ f/r the weighted angular sum is
 (1/144) I_f − 1/1152.
Therefore the nonlocal ORDINARY spin endpoint variation of the mixed P1 source, in LLC-normalized selected scalar component, is
 δ_X P1|selected = -g²/(32π²) [ I_f/144 - 1/1152 ].
Equivalently in the common prefactor -g²/(256π²), its bracket is I_f/18−1/144. Each coefficient is exact in the specified common radial source cutoff. No local proper counterterm has been fitted to absorb it.

## 3. Use in the complete longitudinal Ward, and limits

The complete ordinary background-covariant Ward derived earlier equates the longitudinal external gauge variation to minus the induced spin/end variation. With the whole gauge-covariant P-source response, including all proper forest covariance, external gauge/end shifts and scalar normalizer, the corresponding mixed-source nonlocal longitudinal gauge contribution is the OPPOSITE of the number above. Thus these two pieces cancel, including their nonzero radial logarithm and finite term, when assembled in that complete Ward family. This is stronger than saying the longitudinal term vanishes or replacing the full nonlocal P1 by its ideal local R coordinate. The pure local R variation +5g/6 for a local ℓ source remains a separate exact check and requires its own opposite gauge companion in any fixed section. EOM/relative source and actual field-coordinate restoration are not bypassed by either result.

This computation evaluates one side of the exact background-gauge Ward relation; it is NOT an independent direct integration of all corresponding external-gradient gauge graphs. It needs the complete ordinary background gauge-covariant proper forest identity and induced source/end variation, as previously stated. The actual high original lattice field may not yet have been matched to that same covariant subtraction. A nonlocal P1 endpoint under f outside the shell cannot be replaced by local polynomial H jets, which is exactly why the finite radial constant -1/1152 was obtained here. Point-supported P proper coefficient and possible actual high coordinate shear are still separate. This result concerns the linear-current spectator longitudinal part only, not the responding-current square, nonlinear current, or remaining source/local finite bracket. No total physical qP/Q2 equality or score claim.

Companion check_twist_comparison_BS_qP_longitudinal_nonlocal_P1_spin_endpoint_dec29.py reproduces the full signed allocation sum and exact radial constants.
