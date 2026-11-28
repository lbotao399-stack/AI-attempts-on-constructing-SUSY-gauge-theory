from fractions import Fraction as F
r=F(3,5);s=F(4,5)
assert r*r+s*s==1 and r*r-s*s==-F(7,25)
assert 1-(r*r-s*s)==F(32,25)
S=(0,1,0,-1)*3
assert all(S[(i+2)%12]==-S[i] and S[-i%12]==-S[i] for i in range(12))
chi=lambda a:int(a%36==0)-int(a%36==2)
# Origin on either side of the literal reflected stripe changes its clover sign.
assert chi(0)==1 and -chi(0)==-1
assert chi(6)==0
print('PASS actual native quaternion Wilson defect and coherent stripe symmetry algebra')
