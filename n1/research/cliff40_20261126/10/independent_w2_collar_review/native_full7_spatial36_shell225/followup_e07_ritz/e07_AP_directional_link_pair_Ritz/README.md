# Original adaptive directional Wilson pair: finite heat and positive Ritz gain

Original N6 beta8 AP, zero bare mass. Replace onsite pair counts with three gauge-adapted native pairing wavefunctions b_j=omega(P_j†)/18, P_j=(i/2)εσ_j(T_j−T_j†). Directed blocks are disjoint, ||P_j||²_F=648, and these two-particle physical outputs are orthonormal. Their coefficients transform as a gauge-covariant two-form and each involves one adjoint link, so K b_j=q2 b_j exactly. This avoids assuming K invariance of a nonlinear fieldwise Bogoliubov eigenspace.

Actual inputs are g_j=l†b_j=f∧b_j. Pair outside the four magnetic spatial links gives price η q2, η=q1⁴; overlap with one leaf gives 2⊗1=1⊕3, hence prices η or q1³q3. Their minimum is k=q1³q3>1/5 and maximum η<.46 by exact Bessel bounds. For unit directional coefficients, ||Σ P_j† a_j/18||≤sqrt3/18, so native exterior wedge Haar Gram is 486I minus positive correction ≤4.5I. Thus ≥481.5I. The orthogonal g0=f has exact K-pulled metric 486/η. Three-particle D block lies between 481.5/η I and 486/k I.

Original l†Kl≥|g0><g0|+q2 Σ|g_j><g_j| by exact output prices. After finite K pullback each frame norm has lower bound from 481.5/η. Thus G1row>2.9 Tr(Π_W X^6)/Z for positive trace, where W=K^-1/2 span{g0,g_j} and Z is the actual same AP trace, not static Fock normalization.

## Uniform signed coherence under the actual spatial measure

Combine b=omega(D) with D=P†/sqrt972. In the native Gaussian Y=A_s^-1, Q=Y P†M, F31/F00=omega(Q)∧Y (fixed squeeze convention). d0=f†Yf; h=(omega(Q)∧)†[f∧omega(D)]=α f−D Q†f, α=Tr(Y P† M P)/(2 sqrt972)≥sqrt972/85. This uses M≥1/7, Y≥7/85 from actual Wilson geometry. Set L=M^1/2 P M^1/2: Q=M^1/2(I+L†L)^-1 L† M^1/2 gives ||Q||≤1/2 since σ/(1+σ²)≤1/2. With Y≤1, |f†Y D Q†f|/d0≤3 sqrt(85/7)/(2sqrt972). Exact rational comparison gives Re f†Yh/d0 >.19 wherever f≠0. If squeeze convention's fixed sign is negated, change b to −b once, not fieldwise. Hence the signed coherence survives actual outer Haar integration with v_W F00 retained.

The upper angular metric on the two-source normalized block charges sqrt(k/η)>.65. For true m0=N00/(486/η), use trial [1,3/25] and second diagonal ≥0; exact rational Rayleigh sixth gain >1.09 m0^6, and therefore same for Tr(A_4^6). Prior exact odd/trivial sector share >1e−27 and the true temporal compression inequality give sufficient matched Z_sector/m0^6<3.16e160 for G1row>1e−187; this final ratio is not measured.

## Real fixed-field controls

Native 1296-mode Gaussian 4×4 block retains wedge³Y and squeezed (omega∧)Y(omega∧)†. Deterministic nonflat and pinned archive seed819000 t0 replay at m0 give pair F33/F11=1.30–1.58 (95–96% squeezed), F13/F11 up to1.14/1.23. Even charging conservative actual upper heat metric, the fieldwise sixth-power gains are 444.7599 and 914.0521 over g0, vs ~1.00005 with onsite pairs. Common original v_W F00 is accounted for in the recorded log. These are checked fixed gauge controls, not outer integration or thermal estimates. No sampling/GPU/publish.

Replay python -B -W error check.py; native.py [pinned NPY] with 2 BLAS threads for static controls.
