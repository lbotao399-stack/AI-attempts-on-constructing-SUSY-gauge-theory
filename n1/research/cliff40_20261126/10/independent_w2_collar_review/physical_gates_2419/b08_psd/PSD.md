# The positive doubled Ward inequalities that really follow from physical transfer
Original complete N36 thermal AP θ=0 Wilson–Majorana trace, t=12, original full point χ probe, all four spinor projections and gauge Gauss projection retained. Sources authenticated from aac65b7e7e20d09d761487254c62fb962c06301c n1/research/stage41_physical_20261125/mass/physical_ward_reflection_and_spectrum.md, Eqs (1)–(18), and PR105 b4a66ceb81c213c5c6a01308e2c49afa52611745 n1/research/wilson_physical_flux_current/README.md §5. No source cutoff, parameter tuning, sample, GPU or Git.

## Valid doubling at the exact physical transfer
Let T>0 be the original injective trace-class transfer in the full physical Hilbert space, with λ_r>0. Every complete marked strip A (including its actual fermion ordering, source support, and all electric/magnetic leaves) fills precisely two time steps. Define a reflected/adjoint doubled source matrix on any finite family of such strips:
```
X_A(t)=Z^-1/2 T^((N−t−2)/2) A T^((t−2)/2),
G_AB(t)=Tr(X_A(t) X_B(t)†).
```
This is PSD because any source polynomial combination has squared Hilbert–Schmidt norm. This is a **reflection/adjoint** construction, not positive definiteness of the physical C/Cγ0 matrices; the right strip for original mixed entry Tr[T^(N−t−2) A T^(t−2) B]/Z corresponds to X_(B†), not X_B. At a coincident/shared boundary the physical joint insertion contains a single complete coherent polynomial; never define its contact by multiplying isolated marked strips. Formula uses separated supports as in source (14).

Physical spectral bookkeeping makes an additional sign-bearing inequality possible. Write
```
w_rs(t)=λ_r^(N−t−2)λ_s^(t−2)/Z,
h_rs(t)=λ_r^(N−t−3)λ_s^(t−3)(λ_s²−λ_r²)/(2 Z).
```
Let G^sym mean the doubled Gram from the averaged weight (w_rs+w_sr)/2 (equivalently average of G at t and N−t on the SAME fixed strips). Both G^sym(t) and −∂0^c G^sym(t) are PSD for 4≤t≤N/2 when original supports are separated: the latter weights are
```
(−h_rs−h_sr)/2
 = (λ_r²−λ_s²)[ λ_r^(N−t−3)λ_s^(t−3)−λ_s^(N−t−3)λ_r^(t−3) ]/(4 Z) ≥ 0.
```
At N36 t12, the two exponents in brackets are 21 and 9. At t=N/2 this derivative matrix is exactly zero despite the possible nonzero ordinary Gram. This sign property holds for this complete physical **time-symmetrized adjoint** generating-source form. It neither imposes numbers on the physical interacting trace nor claims that a measurable gauge complement itself has a positive-transfer representation. Restrict only by a separately proved reflection-positive doubled insertion, not a generic indicator depending on all Euclidean times.

The original oriented spectral derivative instead has h_rs of both signs. Its positive/negative eigentransition pieces with |h_rs| weights each define genuine PSD doubled Gram matrices on source strips. These can give unconditional **upper** magnitude bounds without presuming a gap: for any weight nonnegative w (including |h|) let E_A(w)=Σ_{α,r,s} w_rs |A_α(r,s)|² and E_(B†)(w) the reflected probe norm. The two projected spin traces simultaneously obey
```
||(ℓ1(M),ℓ2(M))||_2 ≤ 2 ||M||_F ≤ 2 sqrt(E_A(w) E_(B†)(w)).
```
Here M is the original mixed αβ sum with weight w, or signed ±w in the derivative; multiply one Gram vector by the literal known sign on each transition. Bessel follows since C/2 and Cγ0/2 (dualized for the trace) are orthonormal in Frobenius inner product, and entrywise Hilbert–Schmidt CS yields the second bound. One may also use the two separate |h| sign pieces and add the two bound terms. The chi/chi-column uses literal full χ at the point; the tau derivatives use the original electric current sink and full probe; s retains both electric/magnetic parts. Neither finite positivity nor known kinetic contact supplies the needed actual E_A scales or relative determinant orientation. A source-specific energy tail could be bounded by applying the same positive Gram only to the tail; a pose of uniform full-χ source boundedness has not been proved.

## Why symmetrizing does not rescue the original sign or replace contact
For a pair with λ_hi>λ_lo and r=λ_lo/λ_hi, the ratio of largest oriented absolute derivative weight to the positive symmetrized derivative weight is exactly 2/(1−r^(N−2t)). At N36,t12, r=.999999 already costs >166667. Without proved uniform separation on actual active transition support (or a separately proved near-diagonal source cancellation), no finite universal constant converts this slope Gram to an original oriented bound. The unsymmetrized terms carry one energy difference; the positive symmetric version is quadratically suppressed at near-degeneracy. An energy gap would only give a magnitude bound, not the original C/Cγ0 sign. Verified algebra controls both time orientations and PSD of finite exact adjoint-source families; those finite spectral arrays are deliberately auxiliary, not assumed ambient data.

Literal original Clifford relation from physical source Eqs1–5 survives unchanged: T0=γ0χ^E and S0=γ0χ−2T0. Thus s1=∂0^c c2−2tau1, s2=∂0^c c1−2tau2, and the genuine wedge cancellation removes only the −2tau admixture in P=s2*tau1−s1*tau2. It does **not** drop either original projection/contact/ordering whole. The actual electric kinetic contact of PR105 Eq9 is a bounded truncation anticommutator in the original physical trace (at sufficiently large beta) and has magnetic and commutator pieces separate. At the true thermal midpoint the original separated symmetry forces c1=tau1=s1=0 and D=P=0 at every beta, compatible with that strictly positive contact. Therefore contact positivity cannot be substituted as a lower bound for the original separated Ward determinant. The previous native stationary C-projection minor −16/5625 is also retained as an actual counterexample to unreflected projected-matrix PSD, not to this new valid adjoint-source Gram.

The end-to-end original B08 inputs remain both signed raw chi-column triplets (c_i,tau_i,s_i) and common signed Z along the same connected chart, or genuinely equivalent fixed-source stencil data including the full χ point probe. Nothing here pays signs on the actual unknown exterior, the physical terminal beta0, or the negative-only reflected mass bracket. Replay `python3 -W error -B check.py > psd.json` with pinned sources on Mac; no numerical interacting source data manufactured.
