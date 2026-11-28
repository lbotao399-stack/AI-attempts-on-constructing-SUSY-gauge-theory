# E07 complete spatial quadratic closure and scoped common-grade tail
 
Actual N6 original dominant h0, h entire sphere and original full tilted32 r. Grade kinetic s and w formally; this packet obtains the final `lambda_s lambda_w` coefficient of the full original k=0 signed moment. q kinetic grade zero here, *but literal magnetic q source remains and scalar reference is unchanged*. Its dependence on qvec alone is linear.
 
Write V=ws=(V0,Y), q=(x,v), so `Uvec=(q^-1 V)vec=xY−V0 v−v×Y`. For spatial source tensor T linear in v, whole q-direction average of T:Uvec² retains only the cross of xY with −V0 v−v×Y; odd first/third moments vanish, and E[v_i v_j]=r_q² δij/3. At a fixed nonzero physical q source radius r*, evaluate its three genuine Cartesian source orientations, sharing one original base60 r/h factor, and contract with `(-2 E_q[x r_q²]/(3r*)) Y⊗(V0 e_i+e_i×Y)`. No q angular sample approximation.
 
For s=(a,r e),w=(b,t f), c=f×e,g=e·f, V0=ab−rt g,Y=br e+at f+rt c. Separate actual native symmetric and antisymmetric adjoint drivers in both s and w. Source coefficient divided by its anchor products has homogeneous radial factors sS=r²,sA=ar,wS=t²,wA=bt. Independent e/f axis parity removes every angular summand not matching SS=(even,even), SA=(even,odd), AS=(odd,even), AA=(odd,odd). In survivor terms all radial roots pair into exact powers. With A=E_40[(1−a²)²], B=E_40[a²(1−a²)], and `[X,Z]=T:(X⊗Z)` after tracefree projection, exact surviving output contraction shapes (prior to common q factor) are:
* SS: A²(−g[c,e_i]+[c,e_i×c])+AB([e,e_i×e]+[f,e_i×f]).
* SA: B²[f,e_i]+AB(−g[e,e_i]+[e,e_i×c]+[c,e_i×e]).
* AS: B²[e,e_i]+AB(−g[f,e_i]+[f,e_i×c]+[c,e_i×f]).
* AA: B²([c,e_i]+[e,e_i×f]+[f,e_i×e]).
Here T is the *actual polarized kinetic coefficient per driver pair*, not a fitted tensor. The retained scalar contractions have f-degree≤4 and are axisymmetric after fixing e; exact normalized Gauss3 covers the relative cosine.
 
Use complete exact Lebedev26 h directions and full 36-point tilted r on the actual r/h base (936 direct verified base factors). The now genuine mixed native inverse coefficient is −Ys Xw−Yw Xs and Pf ratio coefficient TrYs TrYw/4−Tr(YsYw)/2, with positive original Pf normalization and literal spin trace. Directors separately audit both paired insertions. Strict final (s×w) output [3.71883846822426,3.72081375257698]e−13; complete native degree1+degree2 [−2.55557577622976,−2.55484845437763]e−11. Remainder must contribute ≥2.55484845437763e−11 to overturn negativity. No claim about physical common grade λ=1.
 
**Joint higher-degree remainder (formal weak grade only).** For common complex z on q/s/w kinetic blocks, each native skew update rank≤8; marked-bordered Pf total degree≤12. Scalar source moment F(z) has same bound and same actual full support. At R=3/8, native M(z)=I+Δ(z)K has inverse ≤1/(1−2ρ), ρ=.235, because all original Δ blocks have norm≤2 and complex scaling on the other three is ≤1. Actual base Pf(z=0)>0 and native amplitude Pmax M_blob<.078. Relative Pf growth ≤(1+R*2ρ/(1−2ρ))^12 by rank≤24 of the changed block; square-root analytic through the whole disk. The native raw spin2 source cap includes √5<9/4, true E|qvec|<.36 and tilted E|rvec|<.3, giving |F(z)|≤.594145 on |z|=R. Cauchy plus exact finite degree bounds higher terms by 11.266768 λ³ for 0<λ≤1e−6, hence F(λ)/λ<−1.63667e−11 there. This is rigorous under the same original integration support, but **formal kinetic scaling only**, not physical deformation of gauge links. At λ=1, the best direct amplitude here bounds the remainder by .018955, about 7.42e8 times too large to sign the unscaled physical result. Explicitly no physical tail closure.
 
Cold replay in packet (one CPU, no GPU, sample or Git):
    OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python -B -W error fifth-spin2-mixed-sw-moment.py ../e07_screw_lowN_true_shared_face/native.py ../legacy
    python -B -W error fifth-spin2-common-degree-tail.py
