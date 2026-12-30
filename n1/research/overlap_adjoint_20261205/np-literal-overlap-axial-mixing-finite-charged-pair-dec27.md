# Literal AP bare ν mixing with a gauge-invariant centered charged pair: full finite Gaussian contraction

Independent /root/947_breaking_scope, Dec27 UTC. No score or repository write. Source pins as in np-literal-overlap-axial-mixing-bare-loop-dec27.md (npcoef) and np-literal-overlap-axial-mixing-independent-audit-dec27.md (944math); donor centered-slot convention, local axial Ward, literal half-overlap q Hessian. Uses 947local checker check_overlap_q_hessian.py SHA256 b7cc719ee3565bad4549e8de01c3248a235de88d3f20f63941e1a300b85dec22. Actual AP finite stencil, toron-deleted Gaussian gauge covariance, not actual full interacting measure, not a continuum limit. This tests gauge-invariant pair directly rather than single external spin row.

## 1. Exact expression and phases

Canonical A(k) with midpoint phases e^{ik(x+mu/2)}, Fourier normalization 1/sqrt(V), V=N^4. Feynman gauge covariance δ_color δ_direction δ_{k,-l}/hat k², gauge zero deleted. Spin AP kinematic orbit, periodic gauge and profiles. Native Γ=γ1γ2γ3γ4, D=(1+Γ sign H)/2, centered source spin matrix S=D^-1−I, field-order propagator −S C^-1. At x,y the raw centered gauge-invariant charged bilinears B±=½ ξ^T C P± ξ. Their pair conditional at invertible D is W=−½ tr(P+ S_xy P− S_yx), trace spin,color; all same-charge internal self contractions vanish by centered GW anticommutation. Keep undivided minors if discussing singular D; here perturbative neighborhood identity is invertible. Independent nonflat 2³×4 small-random-link Wick with actual color sums and native C gave W_trace=.001496096926849915+3.23e−27i vs W_field=.0014960969268499153−3.40e−18i. In this frame B+=−sum λ+0λ+1, B−=+sum λ−0λ−1, field Wick agrees. No field-order sign guessed from magnitude.

ν=−tr signH/2. Its Hessian Q_{mu,nu}(k,l) per single color includes both sequential orders of sign, and color trace −2 times factor −1/2 yields +1. Same-link H'' contribution in ν trace zero (independently proved in Hessian memo), but D'' contribution to S'' must be retained. Derivative S′=−D_o^-1 D′ D_i^-1. Mixed Hessian S″=D_o^-1(D′_k D_mid^-1 D′_l+D′_l D_mid^-1 D′_k−D″)D_i^-1. The Fourier kernels have e^{i(p+k)x−ipy} for one derivative, e^{i(p+k+l)x−ipy} for two, spin average over AP p. These strip generator and factors 1/sqrt(V) or 1/V. W″ has exactly four terms: S″_xy S0_yx and S0_xy S″_yx (“same line”), S′_k,xy S′_l,yx and reverse (“distinct line”). Trace inserts P+ and P− in field order. Color trace of B_a²=−2 and W factor −1/2 give +1 each; sum a=3.

With q(F)=sum_z F(z)ν(z), Fhat_P=V^-1 sum_z e^{-iPz}F(z), the connected g⁴ coefficient is 1/(2V) sum_{k,l,mu,nu,a} Fhat_{−k−l} Q_{mu,nu}(k,l)/(hat k² hat l²) W″_{aa}(-k,-l). Factor 1/2 comes from ν2 and W2 Taylor halves times two cross Wick pairings, and 1/V from W″ two gauge insertions. Disconnected vacuum and normalization terms cancel; q2 W0 covariance zero because W0 constant, W′ trace zero by single color generator. Thus no determinant or measure correction at g⁴ in this formal sector. When evaluating W″ on −k,−l use literal unwrapped midpoint momenta throughout to cancel reciprocal shifts. This is distinct from physical higher-loop RG mixing.

## 2. Completed finite result

N=4 all AP spin, root x=0, y=2 e4, F=(1+cos(πz4/2))/2, discrete F(x)=1, F(y)=0 (point labels, not open-neighborhood continuum plateau). Constant q mode exactly zero by index, Fhat_{±P}=1/4, P=(0,0,0,π/2). Free W0=.004332964334081665+7.22e−35i. For each ±P use all k, l=P−k, exclude zero k or l, all mu,nu (absolute Q<1e−15 numerically skipped; no interval certificate). Weight +3 Q/(8V hatk²hatl²). No Monte Carlo.

Mode +: same 4.7257705130990344e−8 +1.4313e−24i; distinct 4.59435816731941e−9 +5.15e−26i; sum 5.1852063298309754e−8.
Mode − independently: same 4.725770513099034e−8−3.58e−24i; distinct 4.594358167319408e−9−1.19e−24i; sum 5.185206329830975e−8. Max longitudinal Q Ward residual1.99642e−17. Thus total:
same lines 9.451541026198069e−8;
distinct lines 9.188716334638818e−9;
sum **1.037041265966195e−7**;
normalized to W0 **+2.3933759569843934e−5**.
Relative to exact free axial Ward contact ⟨I_FW⟩0=−2W0, coefficient −1.1966879784921967e−5.
Distinct lines ~8.86% total, cannot be dropped at finite spacing. Signs agree with npcoef primitive negative density-to-axial-divergence mixing and positive charged-pair logarithm prediction. Finite N4 value is not evidence of logarithmic asymptotic, not a fitted physical source or nonperturbative result.

## 3. Exact contraction implementation (floating arithmetic)

Run OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 python. Reproducible script evaluated independently. No repo changes.
The exact executable is `check_overlap_axial_mixing_finite_charged_pair.py` beside this note, using the neighboring literal Hessian source.

No claim of actual native axial endpoint or Q correction without same-history source matching. The finite Hessian test supplies the concrete signed gauge-invariant contraction including same-line, seagull and distinct-line pieces.
Independent model-family review pending.

Root independent executable replay completed both opposite modes, matching the documented same-line/distinct-line sums and signs to floating precision; max longitudinal residual 1.997e−17. This is a finite reproducible validation only.
