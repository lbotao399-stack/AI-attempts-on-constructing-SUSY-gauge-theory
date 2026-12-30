# Spectral positivity and a conditional mass-gap obstruction to exact one-loop scaling

Research-only. Uses actual old e=0 selected hierarchy only under additionally stated common physical charge/domain, Lorentz continuation and **positive mass gap** assumptions (not proved). Complements np-fixed-physical-scheme-absolute-obstruction-dec27.md. No grade/repo, no physical nonzero higher/flat coefficient.

## 1. Positivity alone permits a constant physical product despite UV logs

For a positive reflected norm with time-separated smearing, spectral Laplace positivity alone says norm is a Laplace transform of a positive measure (with possible spatial momentum weights). This cannot constrain the finite next coefficient of H_F or H_OS merely from required short-distance powers. An explicit positive-Laplace example on t>0:
    L(t)=log(1+1/t),
    N_O(t)=t^-8 L(t)^2,
    N_φ(t)=t^-6/L(t)^2,
    N_R(t)=t^-6.
Then t^8 N_O N_φ/N_R=1 exactly, and t→0 shows opposing log² and log^-2 amplitudes, correct neutral current leading power. All three functions are Laplace transforms of positive measures. Indeed t^-a is gamma Laplace for a>0, and
 L(t)=∫_0^1 ds/(t+s)=∫_0^∞ e^{-tE}(1-e^{-E})/E dE.
Moreover 1/L(t)=∫_0^1 t^{1-u}(t+1)^u du=t∫_0^1(1+1/t)^u du, hence
 t^-6/L²=t^-4∫_0^1∫_0^1 exp[(u+v)L(t)] du dv.
Exponential of nonnegative multiple of L is a positive sum of convolution powers, and products/integrals preserve positive Laplace form. This is a counterexample only to inference from positivity and UV logarithms alone; not a construction of all SUSY field correlators, spatial Lorentz tensor structure, or selected overlap representation.

## 2. Conditional spectral inclusion from chiral descendants

Use a sufficiently strong actual physical assumption: global positive-energy Q and Q^† realized on a common invariant domain containing local multiplet states, commute spectral translations, annihilate chosen Ω, and their anticommutator on these states equals positive Hermitian a(P0+σ·P) (conventions phase-fixed). Restrict to a compact timelike spectral subspace where this matrix is positive definite. This is stronger than separated local Ward identity alone; verify actual F01/F02/domain if trying to apply unconditionally. Center φ at its vacuum expectation (constant does not change q descendant), R and O vacuum means vanish by spin covariance.

Algebra(16): φ chiral, bar q φ=0; F=2 q_+q_- φ, q_α F=0; reflected bar φ, barF annihilated by the opposite charges. At fixed timelike P, set M_{αβ}(P)={Q_α,Q_β^†}, positive Hermitian. For a state v with all Q^†v=0, canonical odd algebra gives
 ||Q_1 Q_2 v||²=det M(P)||v||².
Proof move Q_1† and Q_2† before/after two creators with anticommutator, annihilator terms vanish, leaving M11 M22−|M12|². On spectral wavepackets the same formula by commuting translations and charges. Thus F's spectral measure is φ's times a strictly positive smooth factor proportional to P² on timelike support, and their spectral thresholds coincide there. Same for conjugate. Further F (annihilated by Q) and barF (annihilated by Q^†) are orthogonal on any such subspace: insert ∑{Q_α,Q_α^†}=2a P0, move one Q onto bra or ket in each term, both kill. Spectral localization preserves domains under stated assumptions, P0 inverse bounded away from zero on compact timelike subspace. Consequently in Algebra(18)
    3 ∂·R = −bar r_A F/a + r_A barF/a,
the spectral norm of divergence is sum of two positive contributions with coefficients |r_A|²/a², |bar r_A|²/a² (r_A nonzero), no cancellation even if same chiral charge mod4. Derivatives cannot create support outside R's spectral support. Therefore if entire non-vacuum physical spectral support timelike with positive mass gap, lowest invariant mass in R's summed component spectral measure m_R ≤ m_φ (and reflected). This does not require knowing a mass spectrum, and does not use uncentered condensate positivity. If massless support allowed, determinant can vanish on light cone and argument cannot imply same threshold there; no unconditional obstruction.

## 3. A positive physical normalization scheme with conditional all-scale obstruction

Use one fixed factorized smooth nonnegative profile h(τ,y)=h0(τ)hsp(y), τ support in [τ0,τ1] with τ0>0 and nonzero arbitrarily near its infimum τ0, spatial compact support and ∫hsp>0. Dilate h_t=t^-4 h(x/t). Define positive reflected norms N_O=||O(h_t)Ω||², N_φ=||[φ−⟨φ⟩](h_t)Ω||², N_R=Σ_μ||R_μ(h_t)Ω||². Use nondegenerate O component/profile; sum vector components rather than signed Euclidean trace, so no cancellation in denominator at large scale. Fixed leading constants calibrate a physical positive coupling g_OS²(t)=c√(N_φ/N_R) with same one-loop logarithmic leading coefficient as running witness (centered subtraction negligible UV). Curvature-square MOM O_S=O√(G_*/(t⁸N_O)). Then |κ_S|²/g_OS⁴ = const / H_OS(t), with
    H_OS(t)=t⁸ N_O(t) N_φ(t)/N_R(t).
Exact one-loop scaling for all t in this one scheme would force H constant.

Under Lorentz covariance, positive mass gap m0>0 and threshold accessibility for chosen components, scaled positive profiles have exponential large-t norm rate
    lim_{t→∞} −(2τ0 t)^−1 log N_i(t)=m_i
where m_i is lowest mass in that field's centered spectral support. Justification: OS spectral norm equals integral |Laplace h0(tE)|² |Fourier hsp(t p)|² against positive joint measure; E≥m_i gives upper exponential rate (tempered growth controlled by smearing). For lower bound integrate masses in [m_i,m_i+ε] of positive spectral weight, momenta |p|≤c/t (spatial transform bounded below near0). Lorentz-covariant spectral tensor measure on a positive massive shell provides such a momentum region of polynomial, not exponential, weight when component couples; finite tensor factors may vanish at p=0 to finite order but do not change rate (or use component sum). h0 nonzero arbitrarily near τ0 and nonnegative gives lower exponential rate for that interval. ε→0. If actual Lorentz/tensor spectral regularity not yet proved, explicitly assume this threshold-accessibility statement; positive energy alone insufficient for scaled spatial smearing.

O nonzero spin2 has zero invariant vacuum mean, so mass gap gives m_O≥m0>0. Section2 gives m_R≤m_φ. Therefore
 lim_{t→∞} −(2τ0 t)^−1 log H_OS(t)
       =m_O+m_φ−m_R ≥m_O>0.
That is H_OS→0 exponentially, cannot be constant. Conditional on gap and physical charge/domain/tensor assumptions, exact one-loop scaling fails at some physical scale in this **specific positive-norm** coupling/O scheme. This does not identify absolute UV leading or next coefficient or which perturbative/flat mechanisms cause discrepancy. Original Running(23) signed Euclidean axial trace coupling need not stay positive at large scales; OS-positive alternative is separately specified. The same reasoning applies to it only if its signed spectral denominator has corresponding noncancelling threshold, not assumed.

If needed, H_OS real analytic for t>0 under standard positive spectral tempered bounds: h0(tE) Laplace and hsp(t p) entire, local complex t strip with |Im t| small relative Re t and τ0 controls spatial growth by E≥|p|; use reflected conjugate analytic continuation of profile factors. Positive N_R no real zeros. Then equality H_OS=constant on an open UV interval would extend to all positive t, contradicting large-scale result. This distinguishes exact equality from a merely formal one-loop asymptotic (which could still hold at all perturbative orders while a flat effect changes IR). Such analytic/domain and mass gap assumptions are not current completed theorem. No claim actual H_F or H_OS nonconstant yet.

## 4. Relation to actual neutral-sector projector

Neither spectral positivity nor the algebraic support implication chooses a topological history. All neutral marked norm readers in fixed massless sector arise from index0 projection; the explicit pair-like admitted region positive at fixed N remains permitted. The conditional mass-gap obstruction would show one-loop exactness fails in one scheme, not attribute failure to instanton–antiinstanton configurations. Need independent all-order asymptotic comparison and signed response to identify beyond-all-orders effect.

Research-only conditional working note under Li Botao; exact raw regulator and source conventions retained. Any conditional +1/π² raw-normalized Born matching requires the still-unverified rootwise derivative label/support-weighted bound and selected-volume trace calibration. A mass-gap-based spectral all-scale obstruction requires an actual mass gap and spectral threshold assumptions, not proved here. No absolute physical coefficient, genuine beyond-all-orders term, different-family certification, or score claim.
