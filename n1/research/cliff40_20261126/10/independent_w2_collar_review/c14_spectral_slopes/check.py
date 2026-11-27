from fractions import Fraction as Q

def certificate(edge, gap, ea, compressed, ed, d_norm):
    """Return strict interval containing log slope of any active top direction."""
    lo,hi=map(Q,edge); a,b=map(Q,compressed)
    g,ea,ed,d_norm=map(Q,(gap,ea,ed,d_norm))
    assert lo<=hi and a<=b and min(ea,ed,d_norm)>=0
    if g<=2*ea: return 'SPLIT_NOT_CERTIFIED'
    if lo<=ea: return 'TOP_NOT_CERTIFIED_POSITIVE'
    eta=ea/(g-ea)
    delta=ed+3*d_norm*eta  # 3 >= 2 sqrt(2)
    assert max(abs(a),abs(b))<=d_norm
    quotient=[x/y for x in (a-delta,b+delta) for y in (lo-ea,hi+ea)]
    return min(quotient),max(quotient)

for edge in ((3,3),('2.999','3.001')):
    n=certificate(edge,1,'.001',('1.49','1.51'),'.01',3)
    c=certificate(('2.899','2.901'),1,'.001',('.69','.71'),'.01',3)
    assert c[1]-n[0] < Q('-0.23')
assert certificate((3,3),'.002','.001',(0,2),0,2)=='SPLIT_NOT_CERTIFIED'
assert certificate(('.001','.001'),1,'.001',(0,2),0,2)=='TOP_NOT_CERTIFIED_POSITIVE'
assert certificate((3,3),1,0,(0,2),0,2)==(0,Q(2,3))
assert certificate((3,3),1,0,(0,0),'.1',2)==(-Q(1,30),Q(1,30))
# Exact rank-one direct-rotation geometry: cosine 4/5, sine 3/5.
# The square of ||U-I|| is 2(1-cosine); it satisfies the claimed bound.
c,s=Q(4,5),Q(3,5)
assert c*c+s*s==1 and 2*(1-c)<=2*s*s
# Independent orientations may not be compared by one arbitrary derivative per cluster.
assert certificate((2,2),1,0,(0,2),0,2)[1] == 1
q=Q(7,10)
assert (q+q*q)<2*q
print('PASS exact sign, split equality, zero-edge, degenerate cluster, signed division, rotation, grade bound')
print('neutral:',n,'charged:',c if isinstance(c,tuple) else certificate(('2.899','2.901'),1,'.001',('.69','.71'),'.01',3))
