from fractions import Fraction as Q
checks=0
for L in range(1,42,2):
    for J in range(1,18):
        P=(J+3)*L-1;p=2*P+1;K=2*J+8
        assert p>0 and p+2*L==K*L-1
        assert J*((L-1)//2)<=P
        for i in range(p):assert i-(p-1)//2==i-P;checks+=1
        Cn=Q(3,2);delta=Q(1,8);k=4*(2/delta)*(2*(260*K*K+K*Cn)+4*K)/L**2
        B=K+2; row=k*24*L**4*(2*B+1)**4;col=3*k*256*(1+B)**4
        assert row/L**2==4*(2/delta)*(2*(260*K*K+K*Cn)+4*K)*24*(2*B+1)**4
        assert col*L**2==3*4*(2/delta)*(2*(260*K*K+K*Cn)+4*K)*256*(1+B)**4
        checks+=2
print('canonical actual Box schedule/lift/row-column checks:',checks)
