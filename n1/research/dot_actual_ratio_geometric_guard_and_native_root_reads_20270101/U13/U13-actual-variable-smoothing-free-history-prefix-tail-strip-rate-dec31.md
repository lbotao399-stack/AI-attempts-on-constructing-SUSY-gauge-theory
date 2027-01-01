# Actual variable-order smooth free history: common prefix tail on a fixed strip

Source: original Spin history §1–3, repo path n1/research/overlap_adjoint_20261205/overlap_schedule_bands_dec26.md, blob 74bd292239c35addb62e0774ca61a0914f78a452, SHA256 51245f90bc6b83250142f974f21a8fa60dbafead1b57a2244ac214a0ca5da127; original Bands (2)–(5), blob f7332454fb005e30cec2a97a8cb97eaced2631b5. This extends fixed-order rate by retaining the actual increasing orders; it concerns only literal free projection, not actual interacting gauge or selected density.

## 1. Same prefix and exact rescaled filter

Fix level s and an admitted single schedule, L_t≥3 odd powers of three, J_t≥6 and 0≤J_{t+1}−J_t≤1. Write A_t=M_{s,t}, A_s=1, m_t=J_t−1. For N>s, let M=A_N, j=m_{s+1}≥5. Write S(z)=sin(z/2)/(z/2) with removable value and S4(ζ)=∏_μ S(ζ_μ). Actual centered aliases ζ_r=p+2πr, q_r=ζ_r/M, and actual H_{s,N} of Spin (1),(3). By exact sine box identity,
 H_{s,N}(ζ/M)= [S4(ζ)/S4(ζ/M)]^j ∏_{t=s+2}^N [S4(ζ/A_{t-1})/S4(ζ/M)]^{Δ_t},
 Δ_t=m_t−m_{t-1}∈{0,1}.
All equalities at zeros via finite centered Fourier sums, denominator S4(ζ/M) is nonzero on actual centered alias chart (|Re ζ_μ|≤πM, fixed thin Im p strip). The target N'>N has identical earlier L/order sequence. M'=A_{N'}, its centered alias roster contains the smaller roster, because both widths are odd. For retained ζ, each A_{t-1}≤M divides M and also M'. No replacement by a fixed-order filter.

For a box factor with denominator S4(ζ/M), finite probability sum bounds modulus by exp(|Im ζ|_1/(2 A)), where A=1 for base or A=A_{t-1} for extra. Same for M'. For the shared factors,
 |S4(ζ/M')/S4(ζ/M)−1| ≤ C |ζ|²/M²,
as S is even analytic, its denominator uniformly nonzero on |Re z|≤π, small Im, and S4 bounded; both S4 denominator values uniformly bounded below. Hence each factor difference ≤ C |ζ|²/M² exp(|Im ζ|_1/(2A)). For the BASE factor and its j powers retain its stronger actual centered bound D_r=∏_μ(1+|r_μ|)^−1: each base factor ≤ C D_r and its difference ≤ C D_r |ζ|²/M² from same numerator. Telescoping the j base factors preserves D_r^j. For each genuinely new t>N, A_{t-1}≥M and
 |S4(ζ/A_{t-1})/S4(ζ/M')−1| ≤ C |ζ|²/A_{t-1}²;
the numerator arguments and denominator arguments stay on same bounded cube. The sum of these upper bounds is ≤ C |ζ|²/M² because successive A grow by factor≥3. Products of all extra factors, or any subset, carry exp(C |Im ζ|_1) uniformly, since Σ Δ_t/A_{t-1}≤1/2. Products of base factors use a fixed C_j D_r^j. Exact product telescope (never divide by the base numerator, which has zeros) gives
 |H_{s,N'}(ζ/M')−H_{s,N}(ζ/M)| ≤ C_j (1+m_N) M^-2 |ζ|² D_r^j.
The same squared-filter difference ≤ C_j (1+m_N) M^-2 |ζ|² D_r^{2j}. Since m_N≤j+(N−s−1)≤j+log_3 M, the constant is independent of N' and all intermediate L.

## 2. Actual alias graph after pole removal

On the same smaller true common strip of Spin/Bands, nonprincipal ζ have |ζ|≥constant, the actual cone lower bound |ω(ζ/M)+k(ζ/M)|≥c|ζ|²/M² and the limiting denominator |ζ·ζ|≥c|ζ|². Exact bare Taylor gives
 |M^-1 sin(ζ/M)/(ω(ζ/M)+k(ζ/M))−2ζ/(ζ·ζ)|≤C |ζ|/M²,
and identically at M'. Thus for common nonprincipal aliases the difference in the actual graph summand is ≤C_j(1+m_N) M^-2 (1+|r|) D_r^{2j}. The absolute sum over Z^4 is finite because j≥5. At new aliases outside old centered roster, either some |r_μ|≥(M+1)/2; actual larger-history summand bounded by C_j D_r^{2j}/(1+|r|), so omitted absolute sum ≤C_j M^{-(2j-1)}. Hence actual nonprincipal u_{s,N} vs u_{s,N'} differ by ≤C_j(1+m_N) M^-2, same after every fixed derivative on a narrower strip by Cauchy. No subtraction of two singular complete graphs at p=0.

Let d_M=M sin(p/M), D_M=M²(ω+k)(p/M), A_M=H_{s,N}(p/M)^2, B_M=(ω−k)(p/M). Original regularized H_M=D_M(1+u·u)+2A_M d_M·u+A_M² B_M is uniformly separated on this admitted strip (Spin §3). The principal alias estimate above at r=0, and bare even Taylor, bound differences of d,D,A,B by C_j(1+m_N)/M². Substitute only into original finite regularized P formula, 1/(1+v·v)=D/H and v/(1+v·v)=(Du+Ad)/H. Its actual two finite free projections obey
 sup_strip ||P_{s,N'}−P_{s,N}|| ≤ C_j (1+log M)/M².
The uniform lower bound and periodic chart gluing are the ORIGINAL Spin §3 analytic estimate, not a new unproved physical hypothesis; native analytic strip replay still separate. On real cube each remains its own free orthogonal projection, compatible with fixed s and variable downstream order. The result is a fixed-s, shared-prefix Cauchy estimate, not uniform in s when j grows. N=s (bare width1) can be bounded by increasing C_j, but no small tail assertion there.

## 3. Actual Fourier coefficients and path consequence

For fixed 0<a<one half of the above common strip width, contour shift on actual periodic Fourier p gives each matrix entry coefficient difference ≤ C_j(1+log M) M^-2 exp(−σ|Y|_1), for a fixed smaller σ>a. Thus the complete positive Fourier sum weighted by exp(a|Y|_1)(1+|Y|_1)^R is at most C_{j,a,R}(1+log M) M^-2. This is the true actual literal free symbol coefficient before covariantization. The same actual 24 order labels on the same fixed level s lifted routes, spin/color endpoint labels and AP signs can be used for both depths, with unchanged weights. On an identical real held native field, transporting their difference yields the same bound times fixed 4 spin and 3 color endpoint constants, and arbitrary period only quotients endpoints after lifted sums. The actual final signed/Hermitian/reality symmetrized kernel can likewise rebind its full physical tagged roster; its finite fixed spin transfer cost16 is already established. This controls the TRANSPORTED FREE SYMBOL, not the complete nonlinear offcap capped binomial projection, whose E labels additionally depend on the chosen full convolution coefficient pairs and cap profile. A fixed common cap and same physical read bank would permit a further exact power telescope; different cap/geometry not inferred. Nor does this assert an interacting measured continuum or all-history physical field convergence. Source note only, no native replay or score.
