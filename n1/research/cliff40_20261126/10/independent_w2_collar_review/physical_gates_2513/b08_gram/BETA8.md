# Matched original N36 β8 AP: extract two signed k=0 anti rows from positive physical norms
Actual vacuum input #160 680b44b7 (source positive.md) and extended original linear/Wick 137808bd (marks.md), periodic spatial/no screw, thermal AP and canonical |m|≤η=1/20155392, N=36, V=N^4. Original physical transfer/source Eqs 4,10,14–18 pinned in physical.md, mass derivative in thermal.md. **The denominator proved at beta8 is signed vacuum Z, not a positive/nonzero Ward D.** No β4 fixed-field result is used. No sampling/GPU/Git.

## Same-law zero spatial momentum, with exact positive polarization
The complete sink is its full original spatial sum; in the true translation-invariant unfluxed trace, replacing the point full χ probe by its spatial sum divided by V_s is exact. Thus use (A_Phi=T_{\sum\Phi/\sqrt{V_s}}) and (B_\chi=T_{\sum\chi/\sqrt{V_s}}) as both full two-step mark operators, keeping all spinor components. No replacing right χ by χE. Their physical transitions preserve spatial momentum and change fermion parity. No one-particle-number assumption enters. Let (Y_alpha=\sum_\beta \overline{C_{\beta\alpha}}B_{\chi,\beta}^\dagger), so the ordinary Frobenius contraction of A with Y gives the actual C trace after conjugation. For the anti derivative rows use two copies of Hilbert–Schmidt states (p,q)=(21,9),(9,21):
```
X_Φ = Z_36^(-1/2) ⊕_{p,q,α} T^(p/2) A_{Φ,α} T^(q/2),
Y_χ = Z_36^(-1/2) ⊕_{p,q,α} T^(p/2) Y_α T^(q/2).
B_op = R²−L²,   L W=T W, R W=W T.
```
The actual C-projected G1 is odd under t↔N−t. Thus its derivative uses h_a exactly, whose weight is (x^21 y^9+x^9 y^21)(y²−x²)/(4Z_36). Consequently, in the original real physical convention,
```
∂G1^Φ(t) = (||γ X_Φ+γ^−1 B_op Y_χ||² − ||γ X_Φ−γ^−1 B_op Y_χ||²)/16
```
for any γ>0, preserving the literal forward-minus-backward sign. Φ=χE is τ2; Φ=χ gives ∂c1=s2+2 τ2. Each displayed norm is a genuine nonnegative double-state Gram contraction on the full positive β8 physical transfer; the signed row is the DIFFERENCE, so no sign is inferred solely from Gram positivity. This is an exact low-degree alternative to spectral sign truncation/Q64. γ is a common balancing reference, not a physical observable alteration (rescale T, both two-step marks and Z consistently if T units changed).

The separate Gram trace terms have physical word lengths 34 (X self norm), 36 (cross), and 38 (B_op Y self norm). All must divide by the SAME original canonical β8 Z_36, never their own shorter/longer partition. Half powers can be avoided by positive weighted `<U,LR U>` after placing T^((p−1)/2) and T^((q−1)/2) on each side (p,q odd). Count as four positive grouped norm receipts at a mass for the two sensitive signed derivatives; their individual true traces can be resolved into at most 96 real trace words naively (three term strips A, YT², T²Y, 6 unordered self/cross pairs; 2 placements; four spin components; two source types, sharing terms between ± forms). This does not certify ability to compute those huge actual β8 words or a finite cap-wide source resolution. The prior matched signed-vs-absolute bound controls original N36 linear marks; it does **not** automatically cover involved 34/38 auxiliary/adjoint words under an independently normalized absolute law.

## Stable matched signed normalization, not an unmeasured Ward path
The authenticated same-law β8 proof gives (Z>\tfrac12\,10^{-28553472}), sign loss <10^-839808 relative Z_+, and original six normalized signed/absolute differences <10^-839792 under the frozen source contract. Numerical raw intervals would be safer expressed relative to one **measured** positive Z_36 anchor, because the rigorous absolute vacuum floor is astronomically conservative. Across this whole cap the actual fixed β8 canonical density gives 0≤∂T≤[6V_s/(1+m)]T, so cyclic derivative gives
```
0 ≤ ∂log Z_36 ≤ 6V/(1+m),
Z(η)/Z(−η) ≤ [(1+η)/(1−η)]^(6V) < 2.719.
```
The known complete thermal state comparison yields ||ρ_η−ρ_-η||_1<0.500001 for fixed bounded tests. This is a normalization/mass transport guarantee, **not a Lipschitz bound on the marked norm difference** with mass-dependent clover strips or an assumption of a small global physical remainder. Need actual marked norm or derivative enclosures across the entire chart for interval certification. Direct physical powers T_m do not commute across m, so no broad transfer-Loewner comparison of all Gram powers is assumed.

For explicit finite acceptance: acquire the two positive norm intervals for each Φ at fixed β8, exactly common source/physical chronology and mass; preserve same Z/ρ scale and covariance before subtraction. Each normalized norm halfwidth ≤2e−7 suffices to bound derived original sensitive derivative error ≤2.5e−8. It then controls s2=∂c1−2τ2 to ≤7.5e−8 and τ2 itself to ≤2.5e−8, IF these actual intervals are acquired. To compare different masses, use same anchor Z and the monotone relative logZ bounds above; do not silently assume unchanged marked spinor states. A generic sharper joint receipt can apply the Hilbert triangle to actual mass changes of X and B_op Y plus normalizer drift, but these source changes are not supplied. Full original B08 sign and D-safe same chart still need the other signed χ-column moments, continuity/coverage and real physical β0 alignment. No full transfer moment numbers currently exist in these files.

Replay `python3 -W error -B check.py > beta8.json` pins actual matched vacuum and physical sources, independently verifies rational normalization bound and a small exact algebraic four-spinor polarization (not a claimed native β8 spectrum), and refuses unresolved signed Z. No sampling, GPU or Git.
