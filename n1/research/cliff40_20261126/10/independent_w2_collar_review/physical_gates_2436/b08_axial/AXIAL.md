# Original axial breaking moment as a signed source alternative: exact identity and limitation
Pinned same original Wilson–Majorana AP θ=0 full χ probe and original t stencil, native local axial law aac65b7e7e20d09d761487254c62fb962c06301c n1/research/stage30_20261124/wilson/axial_mass/center_axial_law.md Eqs (7)–(9). The actual mixed N36 native gauge field is the pinned #160 fixed-field fixture. No interacting ensemble transfer data inferred; no sampling/GPU/Git.

## Valid same-source identity, even through native Pf zeros
Split D=K+R+m as in the original axial law: K anticommutes with gamma5 and R commutes. At chosen sink time u set α=1 on all spatial sites in time u, zero on all other times, including the actual full point χ at time0. The exact variation of original `Phi(u) chi(0)^T` for Φ=χ or χ^E has axial factor i gamma5 on the left only, since both clover Clifford bivectors commute with gamma5. The exact action variation is (i/2) times
```
B_α = λ^T C ([K,α]+{R,α}+2mα) γ5 λ .
```
Hence in original unnormalized integrals, the true mixed matrix M^Φ equals (1/2) gamma5 times the matrix with extra insertion B_α; no axial division and no assumed zero axial Jacobian. For the C projection it supplies the alternative pseudoscalar original mixed mark tr(C gamma5·) with B_α on the same finite two-step support. Taking the true forward/backward difference, use α at time t+1 for that term and independently at t−1 for the other; one cannot use a time-independent source tuned halfway. The two checkable original sensitive combinations are τ2=∂G^χE_1 and ∂c1=s2+2τ2. The remaining original signed χ-column entries are not removed. A *constant* axial rotation acts on the two endpoint components of the C projection, so its paired derivative gives factor 2; the localized single-end identity above has the different, exact factor shown. Cγ0 anti-commutes across gamma5, so the global axial variation of its mixed trace vanishes; this does not make its χ or electric moment zero.

## Why a local axial substitution does not automatically help spectra
The localized support of α is internal to the complete original two-step coherent mark (boundaries u−1,u+1). With external boundary variables fixed, integrate the internal λ alone and make the finite Berezin axial change there. All terms of B_α live inside that same strip (including Wilson term and temporal near-slice terms). Therefore the complete dressed source with all contacts compiles to exactly the same marked boundary polynomial as the original source. It supplies no automatic smaller HS norm or anti-source spectral overlap bound. A shortcut replacing the joint mark by ordered product of isolated operators would change its source/contact data. A global axial insertion conversely spans many strips and is not a local two-step matrix without further transfer analysis. Unlike generic gauge integration by parts, the original local Berezin change is fixed-U and also valid under restriction of the gauge domain, but transferring that restriction to a positive spectral representation requires a separate proof.

For fixed invertible-operator checks, (([K,α]+{R,α}+2mα)γ5=Dα γ5+α γ5D), so with G=D^-1 the connected propagator identity is
```
G ([K,α]+{R,α}+2mα)γ5 G = α γ5 G + G α γ5 .
```
The full disconnected trace is exactly Tr[G(Dα γ5+α γ5D)]=2 Tr(α γ5)=0. The raw Grassmann identity remains valid through all exact zero modes independently of the invertible check.

## True native N36 constructive rejection of dropping breaking terms
Use the actual same mixed U1=q at times1,12,13, static nonflat magnetic U2=r^x1, full χ source and original t=12 separated mark. Spatial neutral sector permits exact 36×36 AP G branches, with original electric F01 and magnetic F12 clover. Independently expand the right side into three exact connected contributions at t−1 and t+1, separately then project/central-difference. At this genuine fixed field the unperturbed pseudoscalar-projected mixed trace vanishes by Clifford support, so disconnected terms do not pollute these individually projected comparisons. The whole source compiles back to the values already frozen for the original native mixed field. At negative m=−1/20155392:
 
| Original row | [K,α] term | {R,α} term | 2mα term |
|---|---:|---:|---:|
| ∂c1 (full χ) | +3.889778656e−7 | +3.889778270e−7 | −3.859786e−14 |
| τ2 (electric sink, full χ probe) | +1.905197709e−7 | +1.905197520e−7 | −1.890507e−14 |
 
Thus native Wilson and kinetic-boundary pieces reinforce rather than cancel here; each omitted Wilson piece is itself larger than prior sensitive 7.5e−8 diagnostic tolerance. The raw signs reverse near positive diagnostic mass except an order 1e−14 mass term; all examples are exact physical *fixed backgrounds*, not source overlap receipts for the interacting transfer. At zero those projected derivatives are exactly zero for this configuration, not an argument that finite axial symmetry was restored. Bare Wilson term is still present and gamma5 rotation changes it.

## A genuine spectrum-gated route if a physical axial component has a gap factor
There is a useful exact conditional upper bound. Split each actual compiled marked component A into ([T^2,Q]+R_{m rem}) using the SAME full physical positive T, after consistent norm rescaling to T≤1, and provide an independently verified original-source operator equality plus the residual. For an ordered pair of transfer eigenvalues x≥y with r=y/x, at N36,t12 (d=N−2t=12≥2),
```
|h_a(x,y)|·|x²−y²| / (−h_s(x,y))
 = x²(1−r²)(1+r^d)/(1−r^d) ≤ 2 .
```
At exact equal x=y both original terms are zero. Thus the commutator part of original antisymmetric derivative is bounded by a **finite positive symmetric-slope Gram** for the actual Q strip and reflected full χ, with factor2 and no near-degenerate blowup. The residual R_rem still requires the prior near/far or direct signed anti-overlap bounds. This is no claim that the Euclidean [K,α] term is [T²,Q]: the former is a finite hopping multiplier commutator, not a physical transfer commutator; moreover gluing it to χ requires exact joint source contacts and commuting a physical Q past a source can generate its own source term. Need true canonical Q / projected relative operator identity and residual source norm on the same law before substitution, not just the name “axial flux.” At t=N/2 the quotient by h_s is not defined and the original reflection zeros have a different proof.

Replay `python3 -W error -B check.py > axial_receipt.json` (~1.5s exact Mac arithmetic). Pins plus original native 36-site neutral helper sources bundled. No actual interacting Q, signed overlap or physical β0 evidence supplied.
