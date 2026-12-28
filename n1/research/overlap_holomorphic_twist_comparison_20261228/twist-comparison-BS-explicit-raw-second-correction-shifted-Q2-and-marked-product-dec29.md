# Complete explicit BS raw second correction: shifted Q2 fan and independent marked two-loop product

Research-only LLC pure BF SU2 finite algebra. Supplements frozen N6 corrected survivor proof by evaluating the previously retained exact marked term m2(S,B), so the entire formal cocycle is now an explicit polynomial. Primary immutable LLC f927e3492c1c8b730026041478fcc8ab62741a4a main.tex 03cf6561b8a6c42e03b77ed6a5c686c1da0d7363, Eq2-17, Eq-product2A, Eq-A-16 and exact marked derivation. No current/source equivalence with actual lattice is inferred.

## 1. Exact shifted Q2 on ordinary SB

Use corrected pure-BF auxiliary component C=ig c+θ b/(ig), variational derivative θ/(ig) ∂_L,c-ig∂_b. Target SB has two b slots and two differentiated odd c slots. Q2 fan requires three spokes, therefore exactly both b and one of the two c. The two outgoing endpoint fields are c, and the unhit differentiated c remains. In Eq2-17 the prefactor is -i/[2(32π²)^2], ordered color chain C_{A1DR}C_{A2RS}C_{A3SE}, scalar density r1 r2 r4 on unit square r1,r2 and simplex (r3,r4). Extracting the two c endpoint fields contributes (ig)^2=-g²; the b,b,c derivatives contribute (-ig)^2/(ig)=ig times θ, with the usual odd removal sign for the one c derivative. Moving θ across two outgoing odd fields gives plus. Hence the common prefactor -g³/[2(32π²)^2], without adding a path-reversal factor already included in the paper.

The shifted output points have coefficient lists
 a=(1-r1+r1(1-r3)(1-r2), r1(1-r3)r2, r1r3),
 b=(r4(1-r2),r4r2,1-r4).
Only one input spoke is differentiated, so use exactly the first moment of its coefficient in each endpoint shift and ordinary two-dotted alternating output derivatives. The density has integral 1/24, normalized means r1=r2=2/3, r3=1/4,r4=1/2, square variables independent from simplex. Thus unnormalized moments a=(1/48,1/72,1/144), b=(1/144,1/72,1/48). The square of the output alternating derivative gives signed binomial (1,-2,1); retain all six labeled input slot permutations (two b slots, one c), odd left removal sign and all integer color sums. The standalone exact polynomial checker obtains, in g³/(32π²)^2 units,
Q2(SB) = -(5/108) δR.
Equivalently Q2(SB)=-5g³ δR/(110592π⁴). This is a raw representative coefficient in the prescribed formal scheme.

## 2. Derive m2(S,B) by the exact marked derivation

The pure c2 scalar at h0,r2,j6 is uniquely R, with δR≠0 (frozen full invariant checker). Consequently no arbitrary Q0-closed ambiguity exists for m2(S,B) in this particular finite h0 scalar block. The strict marked identity at order ℏ² is
 Q0 m2(S,B)+Q1 m1(S,B)+Q2(SB)=γ m1(S,C).
Previously verified m1(S,B)=-g PC/(48π²), m1(S,C)=-g δR/(768π²), and Q1PC=-(g²/(32π²))δR/18. In the same normalized g³/(32π²)^2 units, Q1m1=+δR/27, γm1(S,C)=+δR/12. Since Q0=-gδ, the preceding identity determines
 m2(S,B)=-(5/54)[g²/(32π²)^2] R=-5g²R/(55296π⁴).

## 3. Independent literal two-loop marked topology check

Verify this value directly from Eq-product2A, not merely by assuming the derivation identity gives the right raw product sign. Call its three displayed terms ΓA (two parallel vertices), ΓB (two-spoke fan at first input S), ΓC (two-spoke fan at second input B).

ΓB gives zero: both S spokes are c hits at the same collapsed θ, their product contains θ²=0. Equivalently it would leave a b spectator from B despite the required h0 output.

ΓA has both c slots of S and both b slots of B contracted. The two c derivatives each supply θ_i/(ig); the even b pair supplies (-ig)^2. Composition of the two c left derivatives across the auxiliary θ gives a minus, and the ordered dθ1 dθ2 integral of θ1θ2 gives another minus. The two emitted c factors give -g², so the common coefficient before output derivatives is -g²/[2(32π²)^2]. A is completely hit, so ∂3 acts on no surviving field. The outer two alternating derivatives become -r1r3 times (p1∧p2)^2. The differentiated S Hessian in the displayed ordered c derivatives is -δ_{YV}(p13∧p23) (rightmost odd derivative hits the second c with minus and the first with plus). The shifted S momenta are
 p13=r1(1-r2)p1-r2r3 p2,
 p23=-r4r1 p1+r3(1-r4)p2.
Their wedge determinant is r1r3(1-r2-r4), with no residual derivative on B. The color contraction using b Hessian 2δ_{ZW} and S Hessian δ_{YV} is 2 C_A δ_{XU}=4δ_{XU}. Combining the three minus signs (common factor, reversed outer wedge, S Hessian) leaves minus. The total cubic wedge (p1∧p2)^3 acting on two identical-color ordered odd c output slots is 2R: reversal of the second pair of binomial terms reinforces instead of cancels. Including the displayed density, the remaining nonnegative integral is r1²r3²(1-r2-r4)², with value (1/3)^2(1/12)=1/108. Hence the ΓA coefficient in g²/(32π²)^2 is -1/2 ×4×2×1/108=-1/27.

ΓC hits one c of S and both b of B. The derivative factors are ig θ, the emitted c is ig c. Moving θ past that one odd emitted field supplies minus, so the net after the measure is +g², multiplying the displayed negative ΓC prefactor. The unchanged S c is ordered after the emitted c; its ordinary single derivative sign creates the wedge between shifted hit c momentum and spectator c momentum. At B fully hit, set p1 emitted, p3 surviving S. The hit z23 momentum of S is r1r3 p1-r4 p3; its wedge with p3 is r1r3(p1∧p3). Outer two alternating derivatives give (p1∧p3)^2. The chain contracted with B Hessian is 2 ε_{XZR} ε_{RYZ}=4δ_{XY}. The cubic wedge again outputs 2R. The literal scalar moment of r1r3 against the original r1r2r4 density is 1/144. ΓC therefore has coefficient -4×2×1/144=-1/18 in g²/(32π²)^2.

The sum ΓA+ΓC=-1/27-1/18=-5/54, independently verifying the m2(S,B) obtained from the shifted Q2 fan and derivation. Both graph evaluations retain original signs and input order. This check must not be confused with the previous marked u⋆u calculation with both inputs b-only, whose surviving topology and sign counts differ.

## 4. Entire explicit formal closed lift

The previously proved all-loop cocycle S⋆B+ℏγP/g+ℏ²g²R/(12288π⁴) is now the explicit raw polynomial
 O_BS=BS+ℏ g(PA+2PB-4PC)/(192π²)-ℏ² g²R/(110592π⁴).
There are no higher terms by b-count termination. Direct order2 check in g³/(32π²)^2 units: raw Q2=-5/108 δR, Q1 on x1 contributes +1/27 δR (Q1P=0), Q0 on x2 contributes +1/108 δR; sum zero. Order1 was separately checked, positive Q_n on R vanish, and order≥3 absent after x1 and x2. Leading class BS remains unique nonzero survivor by the full scalar rank proof. The earlier companion's m2 symbol was not an arbitrary free parameter: this note supplies its exact literal value and direct check.

For actual lattice comparison the relative-to-ordered-product R correction still targets +g²/(12288π⁴) under the explicit actual high J pure-spin assay; absolute matching of the entire original F_l=V_l(SB) would additionally require actual two-positive ordered product coefficient m2(S,B) and the full actual source scheme. Do not replace that actual product by this formal number. Neither the new Q2(SB) raw target nor the exact all-order formal correction computes the actual selected qP shell grade2 or its pure-three-spin physical read. No full ring, physical Q2 or score claim.

Companion check_twist_comparison_BS_full_second_correction_shifted_Q2_marked_dec29.py, exact Fractions and complete signed exterior polynomial arithmetic, replay python3 -I -B -W error.
