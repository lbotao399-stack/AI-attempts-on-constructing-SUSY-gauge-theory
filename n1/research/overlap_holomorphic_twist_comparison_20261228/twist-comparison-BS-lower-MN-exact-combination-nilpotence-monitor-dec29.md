# Lower-vector exact-combination nilpotence monitor, insensitive to compatible input/output coordinate shear (Dec29)

This is a new independent necessary formal condition, not a fit to LLC Q1 values. It strengthens the previous observation that the incomplete ordinary held common-scale lower extension is gauge dependent: that partial response fails a component of the nilpotency obstruction which cannot be repaired solely by an allowed local first-positive vector field shift inside the declared complete relative chamber. This is **not a physical or formal counterexample**; it demonstrates the need for the genuine whole source/Ward completion.

## 1. Exact lower vector is a tree boundary

Use relative pure SU2 holomorphic BF in the fixed color/odd normalization of the earlier checker, where δ is the tree relative derivation δc=½[c,c], δb=[c,b] with constant ghost dropped only on invariants. Physical Q0=−gδ in the corresponding LLC units; the next coefficient's overall physical scale does not affect the nilpotency test. Total derivatives are genuine local operators. With x=c_1,y=c_2,u=c_11,z=c_12,v=c_22 and M,N as in the previous vector reduction, define the weight11/2 odd doublet
 B_i= y·b_{1i}−x·b_{2i},
 A_i= c_{2i}·b_1−c_{1i}·b_2 .
The dot uses the actual adjoint color δ and the odd slot before the even one. Independently enumerate the original δ relative differentiated brackets, including the exterior signs. The exact checker proves both components
 δ B_i=M_i+N_i=−δ A_i,    δ(M_i+N_i)=0 .
Thus the particular lower vector M+N is an explicit δ-boundary, not a putative new cohomology survivor.

## 2. A unique pure-spin vector and its two output monitors

Let H_i be any SU2 color-invariant, same-handed relative pure two-spin vector at weight6. In ordinary commuting dotted derivative notation, the two odd letters c_{α},c_{β} have symmetric dotted ranks |α|,|β|≥1 with total rank5 (each physical spinor slot has engineering rank plus1/2). A spin1/2 doublet can only come from ranks2 and3. Indeed tensoring two symmetric dotted tensors yields an irreducible spin at least half their rank difference; (1,4) cannot give spin1/2. For ranks2 and3 the unique vector contraction uses two dotted epsilons with one remaining index. The color invariant pair is necessarily its metric. This also follows without assuming the decomposition formula: list the five independent exterior/color pair polynomials at total bidegree (3,2) and apply the dotted raising operation to target (4,1); exact sparse rank=4, so unique highest-vector kernel. Explicit doublet:
 W_i=u·c_{22i}−2z·c_{12i}+v·c_{11i} .
Independent checker verifies it spans the highest kernel, raising W_2=W_1, lowering W_1=W_2. This exhaustion concerns the full relative **pure-two-spin** local polynomial chamber (total derivatives retained), not arbitrary off-shell physical contacts or unrelated material.

At the previous fixed three-spin monitor A in component1 and B in component2, exact exterior polynomial evaluation gives
 (δW_1)_A=2,    (δW_2)_B=−4 .
We denote these selected color-ordered monomial coefficients by the same previous labels A,B; they are not the parent vector A_i of §1. Hence ℓ(V)=2(V_1)_A+(V_2)_B annihilates the δ image of the entire pure-two-spin vector chamber.

## 3. Necessary nilpotency/cohomological comparison test

For any next relative differential k with δk+kδ=0 in the complete fixed graded relative block, k(M+N)=kδ B=−δ kB. Project to the selected pure-three-spin component (b-count zero): δ preserves b count and increases ghost/odd count, so only the pure-two-spin weight6 vector part of kB contributes. By §2 that is a multiple of W. Therefore
 ℓ(k(M+N))=0
is necessary, regardless of that multiple or the detailed coefficient scale. A compatible first-positive cochain coordinate change modifies k by δa−aδ. On M+N the output-coordinate term aδ(M+N)=0 exactly; its input-coordinate term projects through the same W and is annihilated by ℓ. Thus the detector is invariant under those local relative homogeneous coordinate shears. The condition would require an actual physical comparison map preserving this full relative grading/quotient, the genuine same-state normalized expansion of the reduced differential through this order, and the complete EOM/contact/reference maps. It is not automatically a theorem about every unprojected physical current density.

The independent LLC lower full table has M+N monitor (−1/3,2/3), so ℓ=0 as it must. The earlier incomplete ordinary square plus held force auxiliary extension gives:
- GF1: M+N monitor (−1/6,5/24), ℓ=−1/8.
- GF0: M+N monitor (0,−1/12), ℓ=−1/12.
Both violations are nonzero. They are incompatible with interpreting those particular partial numbers as a complete nilpotent relative differential, even if one allows the stated homogeneous local input field shift. This is an independent structural check of the missing source/longitudinal/current-shell/receiver completion; it does NOT identify the omitted term numerically or imply an actual physical theory fails nilpotency. The actual physical operator comparison still needs its true relative chain map and source coefficients, and neither this exact-boundary test nor an auxiliary regulator defect is a spectral d2 on a nontrivial survivor.

Companion exact checker check_twist_comparison_BS_lower_MN_exact_combination_nilpotence_monitor_dec29.py, 4811 bytes, SHA256 8e94b1c8b4c031c0e40d9e9fce68d627ff2785b57a8cbab13f6d5d6bb7aab682, author independent finite integer/rational replay EXIT0 (under1s). It verifies both tree parent identities, full relative pair highest-vector rank5→4, exact W doublet and selected δW monitor, and the two partial failures. No physical Q1/Q2 or score change.
