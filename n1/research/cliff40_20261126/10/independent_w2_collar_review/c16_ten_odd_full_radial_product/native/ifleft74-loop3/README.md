# C16 native tenth odd: genuine rank-three h5 release

Release real left odd t=(7,2,7,5), one of two strongest one-odd incidence candidates. Original even C1 v=(7,2,6,5) changes from an h6 pair on b=(7,2,5,5), c=(7,3,6,5) to a genuine rank-three h5 on b,c,t. Five other incident odds remain e0; all phases in this hyperedge are +1, phase zero. Five original marked phases elsewhere remain literal. The other parallel route is unchanged. 64 other left odds and original exterior are held. There are 52 touched evens and 43 ordinary primitive bonds, thermal cap 459. The new t's own profile is exp(3ku) F(k²(50+14u))^4, not the previous b/d F7^3 profile.

## True compression

Let X_l(u,v)=exp(kuv) E_l(k sqrt(1-u²)sqrt(1-v²)), E_l the exact positive modified spherical Bessel angular eigenvalue. With radial Haar w define R(v)=∫w(t) W_t(t) X_0(v,t) dt. Then
    H'_l(b,c)=∫ w(v) exp(5kv) R(v) X_l(b,v) X_l(v,c) dv .
This fully integrates original t Haar inside the same even as b,c; it does not average b,c separately. Directed radial matrix products and direct endpoint witnesses carry actual k jets. The ratio of new/old zero modes at (+.6,+.6) relative to (−.6,−.6) is [.971167739083,.971167759084], rejecting a common rescale. At (+.6,+.6), new l1/l0 [.024229616469,.024229636470] is disjoint from old [.023479131261,.023479151262]. Both 145/151 raw rules overlap all 24 old/new anchored kernel windows.

Denote different parallel path mode banks A_l and B_l. Keep directed Gaunt projection l0=A0B0+3A1B1+5A2B2 and l1=A0B1+A1B0+2(A1B2+A2B1). Degree48 exponentials and degree12 series in squared Bessel arguments remain actual finite polynomial apertures. At t the radial degree ≤96+48+48+24=216; at v, three primitive pieces plus axial exponential, including l0 in one branch, give ≤268; other route radial degrees ≤266. Both radial orders are exact for the finite Taylor polynomials, with every half radial power paired. Positive scalar series omissions are well below the 1e−8 raw relative witness pad. Not an approximation that forces branches equal.

E_l/E_0 ≤ [(2l+1)!!]^-1 on primitive argument ≤1, so H'_l/H'_0 ≤ [(2l+1)!!]^-2. Coefficient thermal absolute score ≤45+2l: leaf profile ≤35, t–v dot ≤1, v axial field ≤5, outer kernels each ≤l+2. This changes the loop tail score from 170+4(l+i+j) to 205+4(l+i+j), and leaves its value-tail shape intact. Exact check at E=459 pays physical mixed error .048807044956. New actual perpendicular anchor, p1=.6,p2=−.6, all source directions: 145/151 overlap all 24 raw slots; finite upper −2.184320441876 and actual upper −2.135513396921.

## Replay
From /tmp/c16-six.pPUqrn:
    python3 ifleft74-loop3/scout.py
    python3 ifleft74-loop3/prepare.py
    clang++ -I . -std=c++17 -O3 -fno-fast-math -ffp-contract=off ifleft74-loop3/radial.cpp -framework Accelerate -o ifleft74-loop3/radial
    export VECLIB_MAXIMUM_THREADS=1
    for n in 145 151; do
      f=native48_orbit_shell_sixth_4ax_input_$n.txt
      ifleft74-loop3/radial "$f" > ifleft74-loop3/all$n.csv
      grep '^bank' ifleft74-loop3/all$n.csv > ifleft74-loop3/raw$n.csv
      ifleft74-p1radial/forward "$f" ifleft74/t41.txt ifleft74-loop3/raw$n.csv 0 1 > ifleft74-loop3/join$n.csv
    done
    python3 ifleft74-loop3/check.py > ifleft74-loop3/verified.json
No samples, Git, GPU or score changes.
