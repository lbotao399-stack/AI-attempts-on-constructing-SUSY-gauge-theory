"""Exact seam and Weyl-rectangle checks in the flux control."""
for N in (36,39,48,72,120,216,381):
    M=N*N
    theta_unit=max(1,N*N//17)
    def u1(x,y): return -theta_unit*(y%N)
    def u2(x,y): return N*theta_unit*(x%N) if y%N==N-1 else 0
    def hol(x,y,p):
        return sum(u1(x+i,y)-u1(x+i,y+p) for i in range(p))+sum(u2(x+p,y+j)-u2(x,y+j) for j in range(p))
    for x in (0,1,N-2,N-1):
        for y in (0,1,N-2,N-1):
            assert (hol(x,y,1)-theta_unit)%M==0
            for p in (1,2,3,5,7,10,13):
                assert (2*hol(x,y,p)-2*p*p*theta_unit)%M==0
print("112 exact torus seam plaquettes and 784 adjoint Weyl rectangles.")
