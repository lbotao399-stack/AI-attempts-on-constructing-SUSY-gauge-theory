# Bare axial charged-pair profile comparison and N6 exact finite sum

Independent /root/947_breaking_scope, Dec27 UTC. Prior exact N4 actual pair note np-literal-overlap-axial-mixing-finite-charged-pair-dec27.md (all source pins, signs, literal overlap Hessian, field-order Wick). npcoef np-literal-overlap-axial-mixing-bare-loop-dec27.md, 944math np-literal-overlap-axial-mixing-independent-audit-dec27.md for conditional soft-log/profile extension. Same 947local Hessian file SHA256 b7cc719ee3565bad4549e8de01c3248a235de88d3f20f63941e1a300b85dec22. No grade or repository writes. Purely formal bare Gaussian around identity with torons deleted, not actual full regulator weak limit.

## 1. Exact profile dependence, not a topological invariant

Centered finite Ward I_F=−j_A(dF), ⟨I_FW⟩+⟨δ_FW⟩=⟨ν(F)W⟩. For W=B_+(x)B_−(y), centered δ_F B±=±2F B± in the original Ward normalization; thus δ_FW=2(F(x)−F(y))W. For arbitrary F′−F zero at x,y the exact relation is Δ⟨ν(F)W⟩=⟨I_{F′−F}W⟩, not Δ=0. For smooth f,g smear, require F and F′ identically one/zero on their respective supports; then same contact 2W for every lattice cutoff. With fixed smooth continuum neighborhoods margin, ΔF=0 near sources; the same-line local UV mixing log cancels in variation because free axial contact vanishes; remaining separated kernels have finite power count under accepted 944math bare supplier. Distinct lines generally nonzero finite contribution. Exact identity already holds at fixed cutoff even if profile only equal at point sources, as tested below. The test discrete F values do not prove smooth fixed support asymptotic.

## 2. Orbital symmetry reduction with half-period pair

All AP spin on cubic periodic gauge lattice N even. x=0, y=(N/2)e4. Consider unit Fourier coefficient Fhat_{−P}=1, P temporal harmonic with odd index, possibly also spatial momentum. Each direct summand in k,l=P−k includes both ν Hessian orders, same-line S″, distinct-line S′S′. Proper spatial permutations that preserve P keep chirality and q tensor sign; improper spatial signed permutations swap P+/P− in pair and sign of q. Restoring ordered pair by translation y uses periodic bilinear fields, exchange of even bilinears gives no sign, and total Fourier phase exp(iP·y)=−1. Thus paired sign product +. Reciprocal shifts of k or l in midpoint convention give component signs on both Q and W″ which cancel. This proves each full scalar k summand unchanged within signed-spatial orbit preserving P; same/distinct separately since reflection/translation preserve same-line classification. Use sorted absolute values of k components on P-zero spatial axes, multiply by exact orbit cardinality. Verify direct samples (every 13th orbit) independent of representative. Time inversion may flip P_t, spatial inversion may flip P_s, but again chirality exchange plus half translation gives same complete unit Fourier coefficient. N4 mixed P has 96 orbit representatives; N6 time P has 120 instead of 1296 (6 temporal ×20 sorted triples of absolute spatial components 0..3). No claim for even P or arbitrary unequal support geometry.

## 3. Actual N4 alternative profile

Original F=(1+cos(2πz4/N))/2. Let F′=F+¼(cos(2πz1/N)−1)cos(2πz4/N)=½+¼(1+cos(2πz1/N))cos(2πz4/N), still bounded [0,1], F′(x)=1,F′(y)=0. Constant q mode exactly zero. Previous N4 time unit Fourier coefficient C_t=4×5.1852063298309754e−8=2.074082531932390e−7. New mixed P=(π/2,0,0,π/2) unit Fhat:
same 8.81317903e−8; distinct 1.20380614e−8; total C_m=1.0016985168166105e−7+4.2580190e−24i; ratio alone C_m/W0=2.311808820897927e−5. Direct orbit residual6.20721e−25, Q Ward1.23797e−17.
Four mixed +/- spatial/time modes equal by aforementioned symmetry. Δ numerator=(C_m−C_t)/4=−2.6809600377894486e−8. F′ numerator7.6894526218725e−8, W0=.004332964334081665 gives **ratio .00001774640183716678** vs original .000023933759569843934; Δ ratio−.000006187357732677149. Genuine finite profile dependence despite identical local Ward contact. All values refer to g⁴ coefficient, not physical g.

## 4. Actual N6 time-profile pair sum

N6, separation y=3e4, F=(1+cos(πz4/3))/2. Unit Fhat +P=(0,0,0,π/3), 120 orbit reps.
same 2.38948920e−7−6.07435449e−23i;
distinct 3.42622256e−8−1.07992459e−23i;
total 2.732111454915647e−7−7.154279086232047e−23i;
W0=.0004590814282473737−4.76872e−21i.
Ward residual6.95115e−18; independent orbit check2.00438e−25. By exact ±P equality, Fhat=1/4 each, constant zero, F pair normalized ratio **+.0002975628381816681**. Distinct-line fraction ~12.54%. Compare N4 +.000023933759569843934. Coarse point/cos slope (N6−N4)/ln1.5=.0006748523439872147 vs conditional asymptotic smooth bare log slope 3 C_A²/(32π⁴)=.0038497433455066264 (SU2). DO NOT estimate asymptotic coefficient from these two small point source lattices, and no physical running or native Q action claimed. N6 sign agrees; absolute values still regulator-dependent.

## 5. Actual fixed smooth physical extrapolation protocol

Choose physical torus side L held fixed and disjoint fixed smooth profiles f,g with compact supports around separate x,y. Keep margin δ>0 independent of a=L/N. Choose two fixed smooth periodic plateau profiles F,F′, both 1 near f, both 0 near g, ΔF support disjoint from neighborhoods. At cutoff use their actual samples. For B_phys=a^-3 Braw, B_phys(f)=a Σ f(x) Braw(x). Exact f,g smearing of two translation Fourier kernels with outgoing shifts K,L is
a² Σ_{p,q} fhat_{q−p−K} ghat_{p−q−L} tr(P+ M(p,K) P− N(q,L))
(up to the same spin/color factor as point pair), with normalized discrete profile fhat_r=V^-1 Σ f(x)e^(−irx). Derivation: two kernels carry 1/V each, phases e^{i(p+K)x−ipy} and e^{i(q+L)y−iqx}, sums over x,y each give V times Fourier coefficient; a² is the physical smearing factor, cancels in normalized pair. For direct q convolution use 1/2 Wick factor and q profile Fhat, all odd signs as N4 proof. Keep full source lattice and exact shifts before any low Fourier truncation. Smooth profile Fourier sequences decay faster than powers; a controlled truncation requires the uniform finite mode bound from bare power counting, not merely dropping numerically small coefficients.

Measure R_N(F)=g^-4 connected q(F) pair coefficient / W0(f,g) with same prescription and gauge normalization. Compare R_{2N}(F)−R_N(F) divided by log2 and R_N(F′)−R_N(F). Under accepted bare local mixing supplier, first should approach +3 C_A²/(32π⁴), second should stay finite (no short-contact log; compare differences of finite remainder as diagnostic), agreeing exact Ward with I_ΔF. Keep same-line, seagull and distinct-line separate. Perform N=8,16,... with matched physical profiles and controlled truncation. No claim from point/cos N4,N6. Native interacting RG matching of ν and axial source separately still needed.

## 6. Reproduction code, both completed sums

Run OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 python. Numerical floating contraction, no interval proof. Uses exact stencil sign derivative formula as previous note, caching D1 within representative.
The runnable point-profile orbit checker is `check_overlap_axial_pair_profile_N6.py` next to this note.

Signed independently. Results do not establish native axial endpoint or NP supersymmetry correction.
## 7. N8 checkpoint and exact FFT smearing extension (in progress)

N8 time-point profile launched by extracting exact script in §6 and replacing final calls by run(8,(0,0,0,1)), one CPU thread. Running session32180. W0=7.176537884254626e−5−3.9771172996418703e−22i; 280 orbit representatives, first20 partial same/distinct [3.97291743e−8−4.24e−25i,8.21863086e−9+7.7357e−25i], sampled orbit residual6.08e−27. This is partial only.

Exact smooth smearing reduction: for spin matrices M_p,N_p on AP grid indexed by i in Z_N^4, r=q−p is periodic index difference. Define T_r=Σ_p Σ_{α+,β−} M_{αβ}(p) N_{βα}(p+r). On discrete index arrays this is IFFT(FFT(M)_{−index} FFT(N)_index), summing four spin components, with NO complex conjugation. Then Σ_r T_r fhat_{r−Kindex} ghat_{−r−Lindex}, times a² if retaining physical smearing units. For independent random complex spin kernels on N4 with nonzero shifts K=(1,0,1,0), L=(0,2,0,1), direct position x,y double sum vs FFT correlation differ9.71e−15 for value −1.3408703251949492−2.2927820702334127i. Direct correlation sample residuals2.93e−14,2.25e−14,3.28e−14. Correct code:
```python
axes=(0,1,2,3); neg=(-np.arange(N))%N
shape=(N,)*4
# fixed physical L=1 profiles; alpha=.1 gives nontrivial neighboring sites on N6
r=np.minimum(np.arange(N)/N,1-np.arange(N)/N);u=1-(r/.18)**2
bump=np.zeros(N);bump[u>0]=np.exp(-.1/u[u>0])
f=np.einsum('a,b,c,d->abcd',bump,bump,bump,bump);g=np.roll(f,N//2,axis=3)
fh=np.fft.fftn(f)/N**4;gh=np.fft.fftn(g)/N**4
def reverse(x):
 for a in axes:x=np.take(x,neg,axis=a)
 return x
rgh=reverse(gh)
def smear(M,K,Q,L):
 M=M.reshape(*shape,4,4);Q=Q.reshape(*shape,4,4)
 A=np.fft.fftn(M[...,0:2,2:4],axes=axes);B=np.fft.fftn(Q[...,2:4,0:2],axes=axes)
 T=np.fft.ifftn(np.einsum('...ab,...ba->...',reverse(A),B),axes=axes)
 ki=np.rint(K*N/(2*np.pi)).astype(int);li=np.rint(L*N/(2*np.pi)).astype(int)
 return np.sum(T*np.roll(fh,tuple(ki),axes)*np.roll(rgh,tuple(-li),axes))
```
Replace prior W0 by −1.5*smear(S0,z,S0,z) (common a² canceled in ratio). Replace tr(Hxy,Syx)+tr(Sxy,Hyx) by smear(H,K+L,S0,z)+smear(S0,z,H,K+L), and distinct by smear(sdK[mu],K,sdL[nu],L)+smear(sdL[nu],L,sdK[mu],K). No other changes to weight or Hessians. For smooth F use eta(s)=exp(−1/s) if s>0 else0 and F(t)=eta(cos(2πt)+.3)/(eta(cos(2πt)+.3)+eta(.3−cos(2πt))). It is identically1 where cos>=.3 and identically0 where cos<=−.3, margin over temporal support |t|<.18; odd half-time shifts; F_Fourier real. N6 samples (1,1,0,0,0,1), n±1=1/3, n3=−1/6; N8 samples (1,1,.5,0,0,0,.5,1), modes ±1,±3. For Nyquist n3 of N6 do not double count sign: one coefficient. Spatial orbit reduction still valid because f,g preserve signed spatial permutations and half shift exchanges fields; time P odd. This is concrete fixed smooth physical test algorithm, not yet executed (N8 point calculation currently occupying one process).

N8 later checkpoint at representative60/280 (session32180): partial same8.44712722e−8+2.21601e−24i, distinct1.57154333e−8−1.45621e−24i; independent symmetry residual6.08271e−27. Future speedup folds k↔l=P−k by exact symmetric Hessian and reciprocal phase cancellation, halves temporal reps when P_t odd. Smooth N6 planned after N8: use FFT profile smearing above, fold temporal index as min(i4,(P0[3]−i4)%N), run n=1 and3, physical Fhat weights 2/3 and −1/6, retain same/distinct; code compile checked. Not yet executed.
Threshold bound for point tests: free H gap≥1, ||D′||≤1 and ||D″||≤4 from sign divided differences (six mixed-sign patterns/order, coefficient≤.5, two orders and same-link seagull). Let M_j=mean||D^-1||^j on AP mesh. Hölder yields point-kernel S′ norm≤M2, S″≤2M3+4M2, S0≤M1+1. Rank2 spin trace gives total same/distinct bound B=4(M1+1)(2M3+4M2)+4M2². For omitted exact |Q|<1e−15, total unit-Fhat coefficient error≤(3/2)16 1e−15 B V^-1 Σ_{nonzero k,l}1/(hat k²hat l²). Actual free sums: N4 M1=1.0513082953,M2=1.1111752362,M3=1.1820651310, avg .02451404390, threshold bound3.5775e−14; N6 M1=1.0535928528,M2=1.1209841652,M3=1.2108460528, avg .02938483627, bound4.3550e−14; N8 M1=1.0543136804,M2=1.1252408016,M3=1.2280691048, avg .03298868329, bound4.9272e−14. Conditional on exact Q threshold, not rounding interval certificate. N8 session checkpoint120/280 partial same9.11881783e−8+2.94716e−24i, distinct1.67499004e−8−1.50287e−24i, sym max6.08e−27.
N8 latest checkpoint200/280 session32180: partial same1.06574644e−7+2.86832e−24i, distinct1.85639304e−8−2.38410e−24i, symmetry max6.48666e−27. Smooth N6 standby script also asserts exactly F=1 on all sampled f-support and F=0 on all sampled g-support (broadcast time F to 4D). Do not infer final sum from partial.
Connected Ward clarification: W=1 gives ⟨ν(F)⟩=⟨I_F⟩, so the exact same identity holds for connected q/F and I/F pair coefficients after subtracting scalar means. For any alternate ΔF vanishing on the entire sampled support, Δ⟨ν(F)W⟩_c=⟨I_ΔF W⟩_c. N8 checkpoint220/280 latest same1.06744022e−7, distinct1.85716481e−8, sampled symmetry residual6.48666e−27.
## 8. N8 point result COMPLETED and smooth N6 launched

Exact session32180 final output:
RESULT 8 (0,0,0,1) same/distinct [1.06757538e−7+2.87026647e−24i,1.85721220e−8−2.38698189e−24i], total 1.253296594759076e−7+4.832845783258907e−25i, unit-Fhat ratio .0017463805179776415+1.641237898138491e−20i, 280 groups, Ward max5.321309949678152e−18, symmetry max6.486664733029798e−27. W0=7.176537884254626e−5−3.9771172996418703e−22i. Thus time F=(1+cos(2πt/N))/2 ratio (both ± modes with Fhat1/4)=.0008731902589888208. Distinct fraction .1481861682. Coarse point/cos diagnostic (R8−R6)/ln(8/6)=.0020009151627049513, versus conditional smooth bare coefficient .0038497433455066264; no extrapolation. Only finite algebra/perturbative calculation.

Smooth N6 actual launched session54620 after N8 exited, no overlapped jobs. Actual cutoff sampled profile F [1,1,0,0,0,1], Fhat [1/2,1/3,0,−1/6,0,1/3], nonzero f support81 sites, exact assertion F=1 on every f site and F=0 on every g site. W0=.06692680134136289+2.36851669301279e−18i omitting common a². This is genuine fixed smooth profile sampler, not point. Both n1 and n3 modes planned, 60 orbit representatives each using k↔l. Exact execution code below (same dependencies and single thread as earlier):
The runnable smooth-profile checker is `check_overlap_axial_pair_profile_smooth.py` next to this note.

## 9. Smooth N6 COMPLETE, both Fourier modes
Session54620 finished. Exactly sampled compact smooth support f has 81 sites, g half-time shifted, F=[1,1,0,0,0,1], asserted F=1 on every sampled f site and 0 every sampled g site. Fhat=[.5,1/3,0,−1/6,0,1/3] all included except q zero mode. W0=.06692680134136289+2.36851669301279e−18i (common a² omitted from both numerator and denominator).
Unit n1 (positive P): same 2.02154422e−5+6.95230396e−21i; distinct4.53439985e−6+1.90790046e−21i; total2.4749842053172005e−5+8.860204420225428e−21i; ratio .00036980464562969955; 60 orbit reps, Ward6.95115e−18, sampled symmetry1.65624e−23. Negative mode same by exact chirality/half-translation symmetry.
Unit n3 (Nyquist P): same −5.82541017e−7+7.78634512e−24i; distinct−1.58864471e−7+9.94496909e−24i; total−7.414054876943788e−7+1.7731314213058947e−23i; ratio−.000011077856297252422; 60 orbit reps, Ward5.26878e−18, symmetry5.79246e−24. Nyquist counted once.
Combining 2/3 of n1 and −1/6 of n3 yields same1.3574051636166667e−5, distinct3.049410645166667e−6, total1.6623462283397065e−5, **normalized ratio +.0002483827398026751**; relative to free I_F contact −2W0 gives −.00012419136990133754. Distinct fraction .1834401639. All lattice smearing kernels and Fourier modes included, no profile truncation. Exact code in §8. No numerical asymptotic claim from one smooth N6 point; earlier N4/N6/N8 point profile is a different test. This confirms one genuinely smooth fixed-support sampled gauge-invariant pair has positive bare primitive sign, not full interacting or native RG matching.

## 10. Smooth N8 launched (ongoing)
Exact same fixed physical profiles as §8–9, no substitution of point pair. Session42522 launched after N6 smooth completion; same exact script of §8 replacing final calls run(6,(0,0,0,1)),run(6,(0,0,0,3)) by run(8,(0,0,0,1)),run(8,(0,0,0,3)). One CPU thread, 140 k-exchange/spatial orbit reps per odd mode. Actual support assertion passes (81 sampled sites); F=[1,1,.5,0,0,0,.5,1], Fhat n±1=(1+sqrt2)/8=.301776695, n±3=(1−sqrt2)/8=−.051776695, constant .5, even modes zero exactly by half-shift (computed residuals≤1.53e−16). W0=.08845642295196876+2.015951180004307e−17i omitting common a². n1 checkpoint0/140. Combine 2×Fhat1×C1 +2×Fhat3×C3 after both completed, no mode omissions except exact zero. No final number yet.

Smooth N8 checkpoint session42522, n1 60/140 reps: partial same9.47245074e−5+7.79143523e−23i, distinct2.69276201e−5+3.24939142e−22i, symmetry residual8.34028433e−24. n3 not started. No final coefficient.
Smooth N8 n1 completed session42522: unit Fhat same1.06506056e−4+1.22173701e−22i, distinct2.91350767e−5+1.75079370e−22i, total .00013564113262807764+2.9725307049910066e−22i, ratio .0015334232167824584−3.46111784096346e−19i, 140 reps, Q Ward3.76782697e−18, symmetry2.00207511e−23. n3 in same session started, checkpoint0/140; whole profile coefficient pending. Weight n1 per sign (1+sqrt2)/8.
## 11. Smooth N8 COMPLETE, same physical f,g,F as N6
Session42522 exited after both odd modes. Exact support condition F=1 on all f samples and F=0 on all g samples. Same bump α=.1,r=.18 and smooth temporal F cutoff .3, both fixed physical profiles. W0=.08845642295196876+2.015951180004307e−17i, common physical a² omitted from both numerator and denominator. Fhat n±1=(1+sqrt2)/8, n±3=(1−sqrt2)/8, constant q zero by index, even harmonics exactly zero by half-shift.
Unit n1: same1.06506056e−4+1.22173701e−22i, distinct2.91350767e−5+1.75079370e−22i, total .00013564113262807764+2.9725307049910066e−22i, ratio .0015334232167824584−3.46111784096346e−19i, 140 reps, Q Ward3.7678269676821776e−18, sampled orbit residual2.0020751113891186e−23.
Unit n3: same−5.43456420e−7−2.50984326e−22i, distinct−1.70944251e−6−1.18703569e−22i, total−2.2528989307071313e−6−3.696878950848435e−22i, ratio−2.5469025939817168e−5+1.6251531441935185e−21i, 140 reps, Q Ward6.1810255838984645e−18, sampled orbit residual7.031120655341018e−24. Opposite signs of odd harmonics related by exact time-reflection/chirality exchange and half translation as §2; no duplicate Nyquist issue for N8 n3.
Full weighted profile, including all nonconstant Fourier modes: (1+sqrt2)/4×C1 +(1−sqrt2)/4×C3 gives numerator **8.209996082452688e−5**, same6.433836797244778e−5, distinct1.7761592895414864e−5 (21.63410642%), ratio **+.0009281401856946737**. Relative exact free I_F contact −2W0 is −.00046407009284733683. Matched fixed smooth N6 ratio .0002483827398026751 → N8 .0009281401856946737, finite difference divided by ln(8/6)=.0023628773253012996, but only two coarse grids, explicitly **no extrapolation** or asymptotic coefficient determination. This is finite evidence in actual literal bare gauge-fixed perturbative profile, not physical interacting limit or native axial matching.
Threshold robustness (conditional exact small Q only): multiply point unit-Fhat omission bound by ||f||₁||g||₁. Smooth N6 ||f||₁=12.951448031836627, n1/n3 unit omission bounds7.305012174717273e−12,6.357872843548622e−12; N8 ||f||₁=42.51932034336156, bounds8.907773846821398e−11,7.346149179229777e−11. Weighted ratio errors below 1e−9, not interval proof of arithmetic. All jobs exited, exact script in §8 with the final call replacement in §10. Independent signed final /root/947_breaking_scope.